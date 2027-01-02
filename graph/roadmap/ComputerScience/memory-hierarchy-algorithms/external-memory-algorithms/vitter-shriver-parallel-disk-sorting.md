# Vitter–Shriver: sorting with parallel disks

Vitter and Shriver showed that in the two-level memory model with $D$ independent parallel disks, sorting $N \ge M$ records requires and can be done with $\Theta(\frac{N}{DB}\log_{M/B}\frac{N}{B})$ parallel I/Os, the upper bound by a randomized distribution sort, and treated permuting and the FFT similarly.

**Theorem (Vitter–Shriver, 1994).** In the parallel disk model, internal memory holds $M$ records, each of $D \ge 1$ independent disks stores blocks of $B$ records, and one parallel I/O transfers at most one block to or from each disk, with $1 \le DB \le M/2$. The $N$ input records occupy $N/B$ blocks striped across the disks, and the output is to be written in the same layout. Assume $N \ge M$, so that $\log(N/B) / \log(M/B) \ge 1$. Then:

- *Sorting.* Sorting $N$ records requires $\Omega\bigl(\frac{N}{DB} \cdot \frac{\log(N/B)}{\log(M/B)}\bigr)$ parallel I/Os in the worst case (and on average) for algorithms that move records as indivisible units and learn about their order only by comparisons, and a randomized distribution sort sorts with $O\bigl(\frac{N}{DB} \cdot \frac{\log(N/B)}{\log(M/B)}\bigr)$ parallel I/Os with high probability.
- *Permuting.* Rearranging $N$ records according to a given permutation requires and can be done with $\Theta\bigl(\min\bigl\{\frac{N}{D}, \frac{N}{DB} \cdot \frac{\log(N/B)}{\log(M/B)}\bigr\}\bigr)$ parallel I/Os, the first term coming from moving each record directly with its own I/O; so permuting is as hard as sorting only when the second term is the smaller.
- *Fast Fourier transform.* Evaluating the FFT network (and the related permutation networks) on $N$ inputs requires and can be done with $\Theta\bigl(\frac{N}{DB} \cdot \frac{\log(N/B)}{\log(M/B)}\bigr)$ parallel I/Os.

For $N \le M$ the records fit in memory, and $\Theta(\lceil N/(DB) \rceil)$ parallel I/Os are necessary and sufficient to read the input and write the output. The source also treats matrix transposition, which is not restated here.

## Expansion

The lower bound counts the number of orderings that can be distinguished after $t$ parallel I/Os: each block read can be merged into the memory contents in at most $\binom{M}{B}$ relative orders, and only the first read of each of the $N/B$ input blocks contributes its internal $B!$ orders, so $t$ I/Os distinguish at most $(B!)^{N/B} \binom{M}{B}^{Dt}$ orderings, which must be at least $N!$; this gives the bound. For permuting, count the arrangements of the records in blocks that can be reached, including the choice of the disk addresses as well as of the subsets of records moved at each transfer. The choice of addresses gives the alternative $N/D$ in the lower bound (whole blocks can be permuted with no comparison and no new order inside a block); moving the records one by one is the matching upper bound. The upper bound is a distribution sort that partitions the records into a number of buckets polynomial in $M/B$ per pass using approximate splitters, and assigns the blocks of each bucket to disks at random so that each bucket can later be read with near-perfect parallelism; a balls-into-bins analysis bounds the imbalance with high probability.

Key unstated prerequisites needed before this node is ready for formalization:

- The parallel disk model, striped layouts, and the single-disk external-memory sorting bound.
- The counting argument for I/O lower bounds of sorting and permuting with indivisible records.
- Distribution sort with random block placement and balls-into-bins load bounds.

## Depends on

- [The external-memory model](the-external-memory-model.md)

## Proof depends on

- [The external-memory model](the-external-memory-model.md)
- [I/O complexity of sorting indivisible records on one disk](sorting-io-bounds.md)

## Sources

- J. S. Vitter and E. A. M. Shriver, “Algorithms for parallel memory, I: Two-level memories”, *Algorithmica* 12(2-3) (1994), 110–147, [doi:10.1007/bf01185207](https://doi.org/10.1007/bf01185207) (main theorems on sorting, permuting and the FFT in the parallel disk model).
