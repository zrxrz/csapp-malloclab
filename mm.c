/*
 * mm-naive.c - The fastest, least memory-efficient malloc package.
 * 
 * In this naive approach, a block is allocated by simply incrementing
 * the brk pointer.  A block is pure payload. There are no headers or
 * footers.  Blocks are never coalesced or reused. Realloc is
 * implemented directly using mm_malloc and mm_free.
 *
 * NOTE TO STUDENTS: Replace this header comment with your own header
 * comment that gives a high level description of your solution.
 */
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <unistd.h>
#include <string.h>

#include "mm.h"
#include "memlib.h"

/*********************************************************
 * NOTE TO STUDENTS: Before you do anything else, please
 * provide your team information in the following struct.
 ********************************************************/
team_t team = {
    /* Team name */
    "ateam",
    /* First member's full name */
    "Harry Bovik",
    /* First member's email address */
    "bovik@cs.cmu.edu",
    /* Second member's full name (leave blank if none) */
    "",
    /* Second member's email address (leave blank if none) */
    ""
};

/* single word (4) or double word (8) alignment */
#define ALIGNMENT 8

/* rounds up to the nearest multiple of ALIGNMENT */
#define ALIGN(size) (((size) + (ALIGNMENT-1)) & ~0x7)


#define SIZE_T_SIZE (ALIGN(sizeof(size_t)))

#define WSIZE 4
#define DSIZE 8
#define CHUNKSIZE (1 << 12)

#define MAX(x, y) ((x) > (y) ? (x) : (y))

#define PACK(size, alloc) ((size) | (alloc))

#define GET(p) (*(unsigned int*)(p))
#define PUT(p, val) (*(unsigned int *)(p) = (val))

#define GET_SIZE(p) (GET(p) & ~0x7)
#define GET_ALLOC(p) (GET(p) & 0x1 )

#define HDRP(bp) ((char*)(bp) - WSIZE)
#define FTRP(bp) ((char*)(bp) + GET_SIZE(HDRP(bp)) - DSIZE)

#define NEXT_BLKP(bp) ((char*)(bp) + GET_SIZE(HDRP(bp)))
#define PREV_BLKP(bp) ((char*)(bp) - GET_SIZE((char*)(bp) - DSIZE))

#define GET_PREV(bp) (*(unsigned int*)(bp))
#define GET_NEXT(bp) (*(unsigned int*)((char*)(bp) + WSIZE))

#define SET_PREV(bp, val) (*(unsigned int*)(bp) = (unsigned int)(val))
#define SET_NEXT(bp, val) (*(unsigned int*)((char*)(bp) + WSIZE) = (unsigned int)(val))

static char* heap_listp = 0;
static void* free_listp = NULL;

static void insert_node(void* bp)
{
    SET_NEXT(bp, free_listp);
    SET_PREV(bp, 0);
    if (free_listp != NULL) {
        SET_PREV(free_listp, bp);
    }
    free_listp = bp;
}

static void delete_node(void* bp)
{
    void* prev_blk = (void*)GET_PREV(bp);
    void* next_blk = (void*)GET_NEXT(bp);

    if (prev_blk == NULL && next_blk == NULL) {
        free_listp = NULL;
    }
    else if (prev_blk == NULL) {
        SET_PREV(next_blk, 0);
        free_listp = next_blk;
    }
    else if (next_blk == NULL) {
        SET_NEXT(prev_blk, 0);
    }
    else {
        SET_NEXT(prev_blk, next_blk);
        SET_PREV(next_blk, prev_blk);
    }
}

static void* coalesce(void* bp)
{
    size_t prev_alloc = GET_ALLOC(FTRP(PREV_BLKP(bp)));
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(bp)));
    size_t size = GET_SIZE(HDRP(bp));

    if (prev_alloc && next_alloc) {
        insert_node(bp);
        return bp;
    }
    else if (prev_alloc && !next_alloc) {
        delete_node(NEXT_BLKP(bp));
        size += GET_SIZE(HDRP(NEXT_BLKP(bp)));
        PUT(HDRP(bp), PACK(size, 0));
        PUT(FTRP(bp), PACK(size, 0));
    }
    else if (!prev_alloc && next_alloc) {
        delete_node(PREV_BLKP(bp));
        size += GET_SIZE(FTRP(PREV_BLKP(bp)));
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0));
        PUT(FTRP(bp), PACK(size, 0));
        bp = PREV_BLKP(bp);
    }
    else {
        delete_node(NEXT_BLKP(bp));
        delete_node(PREV_BLKP(bp));
        size +=  GET_SIZE(HDRP(NEXT_BLKP(bp))) + GET_SIZE(FTRP(PREV_BLKP(bp)));
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0));
        PUT(FTRP(NEXT_BLKP(bp)), PACK(size, 0));
        bp = PREV_BLKP(bp);
    }
    insert_node(bp);
    return bp;
}

static void* extend_heap(size_t words) 
{
    size_t size;
    size = ((words % 2) ? (words + 1) * WSIZE : words * WSIZE);

    char* bp;
    if ((long)(bp = mem_sbrk(size)) == -1) {
        return NULL;
    }

    PUT(HDRP(bp), PACK(size, 0));
    PUT(FTRP(bp), PACK(size, 0));
    PUT(FTRP(bp) + WSIZE, PACK(0, 1));

    return coalesce(bp);
}

/* 
 * mm_init - initialize the malloc package.
 */
int mm_init(void)
{
    free_listp = NULL;

    if ((long)(heap_listp = mem_sbrk(4 * WSIZE)) == -1) {
        return -1;
    }

    PUT(heap_listp, 0);
    PUT(heap_listp + (1 * WSIZE), PACK(DSIZE, 1));
    PUT(heap_listp + (2 * WSIZE), PACK(DSIZE, 1));
    PUT(heap_listp + (3 * WSIZE), PACK(0, 1));

    heap_listp += DSIZE;

    if (extend_heap(CHUNKSIZE / WSIZE) == NULL) {
        return -1;
    }
    return 0;
}

static void* find_fit(size_t asize)
{
    for (void* ptr = free_listp; ptr != NULL; ptr = (void*)GET_NEXT(ptr)) {
        if (GET_SIZE(HDRP(ptr)) >= asize) {
           return ptr;
        }
    }
    return NULL;
}

static void place(void* bp, size_t asize)
{
    delete_node(bp);
    size_t csize = GET_SIZE(HDRP(bp));
    if (asize + 2 * DSIZE <= csize) {
        PUT(HDRP(bp), PACK(asize, 1));
        PUT(FTRP(bp), PACK(asize, 1));
        PUT(HDRP(NEXT_BLKP(bp)), PACK(csize - asize, 0));
        PUT(FTRP(NEXT_BLKP(bp)), PACK(csize - asize, 0));
        insert_node(NEXT_BLKP(bp));
    }
    else {
        PUT(HDRP(bp), PACK(csize, 1));
        PUT(FTRP(bp), PACK(csize, 1));
    }
}

/* 
 * mm_malloc - Allocate a block by incrementing the brk pointer.
 *     Always allocate a block whose size is a multiple of the alignment.
 */
void *mm_malloc(size_t size)
{
    if (!size) {
        return NULL;
    }
    size_t asize;
    if (size <= DSIZE) {
        asize = 2 * DSIZE;
    }
    else {
        asize = DSIZE * ((size + (DSIZE) + (DSIZE - 1)) / DSIZE);
    }

    void* bp;
    if ((bp = find_fit(asize)) != NULL) {
        place(bp, asize);
        return bp;
    }

    size_t expandsize = MAX(asize, CHUNKSIZE);
    if ((bp = extend_heap(expandsize / WSIZE)) == NULL) {
        return NULL;
    }

    place(bp, asize);
    return bp;
}

/*
 * mm_free - Freeing a block does nothing.
 */
void mm_free(void *ptr)
{
    size_t size = GET_SIZE(HDRP(ptr));     
    PUT(HDRP(ptr), PACK(size, 0));     
    PUT(FTRP(ptr), PACK(size,0));
    coalesce(ptr);
}

static void shrink(void* bp, size_t asize)
{
    size_t csize = GET_SIZE(HDRP(bp));
    if (asize + 2 * DSIZE <= csize) {
        PUT(HDRP(bp), PACK(asize, 1));
        PUT(FTRP(bp), PACK(asize, 1));
        PUT(HDRP(NEXT_BLKP(bp)), PACK(csize - asize, 0));
        PUT(FTRP(NEXT_BLKP(bp)), PACK(csize - asize, 0));
        insert_node(NEXT_BLKP(bp));
    }
}

/*
 * mm_realloc - Implemented simply in terms of mm_malloc and mm_free
 */
void *mm_realloc(void *ptr, size_t size)
{
    if (ptr == NULL) {
        return mm_malloc(size);
    }
    
    if (size == 0) {
        mm_free(ptr);
        return NULL;
    }

    size_t asize;
    if (size <= DSIZE) {
        asize = 2 * DSIZE;
    }
    else {
        asize = DSIZE * ((size + (DSIZE) + (DSIZE - 1)) / (DSIZE));
    }
    
    size_t casize = GET_SIZE(HDRP(ptr));
    if (asize <= casize) {
        shrink(ptr, asize);
    }
    else {
        void* next_blk = NEXT_BLKP(ptr);
        size_t next_alloc = GET_ALLOC(HDRP(next_blk));
        size_t next_asize = GET_SIZE(HDRP(next_blk));
        if (!next_alloc && asize <= casize + next_asize) {
            delete_node(next_blk);
            PUT(HDRP(ptr), PACK(casize + next_asize, 1));
            PUT(FTRP(ptr), PACK(casize + next_asize, 1));
            // insert_node(ptr); leads block prev and next pointer override original data
            shrink(ptr, asize);
        }
        else {
            void* newptr;
            if ((newptr = mm_malloc(size)) == NULL) {
                return NULL;
            }
            
            size_t old_size = casize - DSIZE;
            size_t copy_size = (old_size < size ? old_size : size);
            memcpy(newptr, ptr, copy_size);

            mm_free(ptr);

            return newptr;
        }
    }
    return ptr;
}














