# Block-transfer and seek cost estimates of the physical join operators

This node collects the disk-cost estimates of the standard physical join algorithms over finite
relations, as statements separate from their correctness. The cost of an evaluation is measured by
the number $b$ of blocks transferred from or to disk and the number $S$ of disk seeks, combined as
$b \cdot t_T + S \cdot t_S$, where $t_T$ is the time to transfer one block and $t_S$ the time of one
seek; writes cost the same as reads, CPU time is ignored, and the final write of an operator's
output is not counted. Merge join is restricted to equi-joins and natural joins (slide 15.32),
and hash join applies to the same two kinds of join (slide 15.33). A worst-case estimate assumes
that no block is in the buffer at the start and that only the least memory the operator needs is
available. Write $n_r$ for the number of tuples of a relation $r$, $b_r$ for the number of blocks
holding them, $M$ for the number of memory blocks, $b_b$ for the number of buffer blocks given to
each input or run, and $n_h$ for the number of hash partitions (slide 15.37). Their zero-based
indices run from $0$ to $n_h-1$; slide 15.33 instead uses its last index as the upper bound.
Assume positive block counts and a positive buffer allocation. Only for $x>M$ and fan-in
$\lfloor M/b_b \rfloor - 1 \ge 2$ put
$L_x = \lceil \log_{\lfloor M/b_b \rfloor - 1}(x/M) \rceil$.
Treat empty inputs separately: an empty relation needs no block reads and yields an empty join.
Sorting $0 < x \le M$ blocks in memory takes an initial read and no external merge passes.
When the hash join's build input fits in memory, use the in-memory case of item 5 instead.

## Expansion

The cited source gives each count below as an estimate under the assumptions stated with it, not
as a theorem. A sound expansion first fixes an exact execution model in which these counts are
theorems (memory of $M$ blocks, inputs stored in $b_r$ and $b_s$ blocks, what counts as one
transfer and one seek, which writes are counted), then has separate pages for:

1. nested-loop join with outer relation $r$ and inner relation $s$: with memory for only one block
   of each relation, $n_r \cdot b_s + b_r$ block transfers and $n_r + b_r$ seeks; when the inner
   relation fits in memory, $b_r + b_s$ block transfers and $2$ seeks;
2. block nested-loop join, whose estimate is on a slide (15.28) that the published slide PDF
   omits: A. Silberschatz, H. F. Korth and S. Sudarshan, *Database System Concepts*, 7th edition,
   McGraw-Hill, 2019, Section 15.5.2 (not read; unverified);
3. external sort-merge of $r$ for $b_r > M$, with $\lfloor M/b_b \rfloor - 1$ runs merged per pass: $L_{b_r}$
   merge passes, $b_r (2 L_{b_r} + 1)$ block transfers and
   $2 \lceil b_r/M \rceil + \lceil b_r/b_b \rceil (2 L_{b_r} - 1)$ seeks;
4. merge join of inputs sorted on the join attributes, assuming that all tuples with any one value
   of the join attributes fit in memory: $b_r + b_s$ block transfers and
   $\lceil b_r/b_b \rceil + \lceil b_s/b_b \rceil$ seeks, plus the cost of item 3 for each input
   that must first be sorted externally;
5. hash join with build input $s$ and probe input $r$: without recursive partitioning, when the
   build buckets of the one partitioning pass fit in memory,
   $3(b_r + b_s) + 4 n_h$ block transfers and $2(\lceil b_r/b_b \rceil + \lceil b_s/b_b \rceil)$
   seeks; with recursive partitioning and $b_s > M$, for balanced partitions whose build buckets
   fit in memory after $L_{b_s}$ passes, $L_{b_s}$ partitioning passes,
   $2(b_r + b_s) L_{b_s} + b_r + b_s$ block transfers and
   $2(\lceil b_r/b_b \rceil + \lceil b_s/b_b \rceil) L_{b_s}$ seeks; when the whole build input
   fits in memory, $b_r + b_s$ block transfers. Skew needs a separate fallback: tuples with one
   common key stay in one bucket after any number of key hashes.

## Depends on

- [Nested-loop and block nested-loop join compute the theta join](nested-loop-and-block-nested-loop-join-compute-the-theta-join.md)
- [Merge join computes the occurrence join (bag semantics)](../coe-merge-join.md)
- [Hash join computes the occurrence join (bag semantics), for every partitioning function](../coe-hash-join.md)

## Proof depends on

None.

## Related topics

- [External merge sort](../../../../memory-hierarchy-algorithms/external-memory-algorithms/external-merge-sort.md):
  the I/O count of merge sort in the external-memory model of Aggarwal and Vitter, which counts
  block transfers only.

## Sources

- A. Silberschatz, H. F. Korth and S. Sudarshan, *Database System Concepts*, 7th edition, Chapter 15
  slides (Query Processing): slides 15.7 to 15.9 (the cost measure: block transfers and seeks, no
  CPU cost, no final write, worst-case memory), 15.22 and 15.23 (external sort-merge transfers and
  seeks), 15.26 (nested-loop join), 15.32 (merge join), 15.33 and 15.37 (the hash partitions
  and their number) and 15.39 (hash join, with and without recursive partitioning).
  Slide PDF of 25 June 2019: <https://www.db-book.com/slides-dir/PDF-dir/ch15.pdf>
