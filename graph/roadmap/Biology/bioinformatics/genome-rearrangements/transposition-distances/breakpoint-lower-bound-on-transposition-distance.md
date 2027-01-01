# Breakpoint lower bound on transposition distance

Let $n\ge 1$ and let $\pi$ be a permutation of $\{0,\ldots,n\}$ fixing both endpoints. A move exchanges the adjacent blocks in positions $[i,j)$ and $[j,k)$ for $0<i<j<k\le n$, without reversing either block. Let $d_t(\pi)$ be the minimum number of moves sorting $\pi$ into increasing order. With $d_b(\pi)$ the number of breakpoints, including the comparisons at the two ends,

$$
d_t(\pi)\ge \frac{d_b(\pi)}{3}.
$$

## Depends on

- [Breakpoints of a framed permutation](breakpoints-of-a-framed-permutation.md): the count on the right.
- [Transposition of adjacent factors](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/transposition.md): the allowed moves.
- [Feasible instances of SORTING BY TRANSPOSITIONS](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/sorting-by-transpositions-feasible.md): the distance is the least feasible move budget.

## Proof depends on

- [Breakpoints under one block transposition](breakpoints-under-one-block-transposition.md): the bound for one move.

## Sources

- [Laurent Bulteau, Guillaume Fertin and Irena Rusu, *Sorting by Transpositions is Difficult*, author-hosted manuscript for *SIAM Journal on Discrete Mathematics* (2012)][bulteau2012sidmaManuscript], §1.1, Property 1.5, and §1.2, Definition 1.6 and Property 1.7.
- Earlier preprint: [Laurent Bulteau, Guillaume Fertin and Irena Rusu, *Sorting by Transpositions is Difficult*, arXiv:1011.1157v1 (2010)][bulteau2010sorting], §1.1, Property 3 on p. 3, and §1.2, Definition 3 and Property 4 on p. 3.
- Publisher’s edition: [Laurent Bulteau, Guillaume Fertin and Irena Rusu, *Sorting by Transpositions is Difficult*, *SIAM Journal on Discrete Mathematics* 26(3) (2012)][bulteau2012sorting] (not read; unverified).

[bulteau2012sidmaManuscript]: https://pagesperso.ls2n.fr/~fertin-g/PAPERS/TRANSPOSITIONS-SIDMA2012.pdf
[bulteau2010sorting]: https://arxiv.org/abs/1011.1157v1
[bulteau2012sorting]: https://doi.org/10.1137/110851390
