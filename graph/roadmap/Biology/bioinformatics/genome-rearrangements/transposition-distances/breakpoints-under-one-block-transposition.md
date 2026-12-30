# Breakpoints under one block transposition

Let $\pi$ be a permutation of $\{0,\ldots,n\}$ fixing $0$ and $n$, where $n\ge 1$. Choose $0<i<j<k\le n$. Write $\pi\circ\tau$ for the result of exchanging the adjacent blocks of positions $[i,j)$ and $[j,k)$, keeping each block in its original order. Thus $\tau$ sends a new position to its old position.

For $x\in\{1,\ldots,n\}\setminus\{i,j,k\}$, the pair $(x-1,x)$ is an adjacency of $\pi$ if and only if $(\tau^{-1}(x)-1,\tau^{-1}(x))$ is an adjacency of $\pi\circ\tau$. The breakpoint count satisfies

$$
d_b(\pi\circ\tau)\ge d_b(\pi)-3.
$$

## Depends on

- [Breakpoints of a framed permutation](breakpoints-of-a-framed-permutation.md): adjacencies and their complement.
- [Transposition of adjacent factors](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/transposition.md): the exchange at the three strictly ordered cuts.

## Proof depends on

- [Counting through a map that is injective on a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card-le-card-of-inj-on.md): the number of uncut breakpoints.
- [Cardinality of a union of two finite sets](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card-union-le.md): the total breakpoint count.

## Sources

- [Laurent Bulteau, Guillaume Fertin and Irena Rusu, *Sorting by Transpositions is Difficult*, author-hosted manuscript for *SIAM Journal on Discrete Mathematics* (2012)][bulteau2012sidmaManuscript], §1.1, Figure 1.1, Definition 1.1, Property 1.3, Definition 1.4 and Property 1.5.
- Earlier preprint: [Laurent Bulteau, Guillaume Fertin and Irena Rusu, *Sorting by Transpositions is Difficult*, arXiv:1011.1157v1 (2010)][bulteau2010sorting], §1.1, Figure 1 and Definition 1 on p. 2, and Definition 2 and Property 3 on p. 3.
- Publisher’s edition: [Laurent Bulteau, Guillaume Fertin and Irena Rusu, *Sorting by Transpositions is Difficult*, *SIAM Journal on Discrete Mathematics* 26(3) (2012)][bulteau2012sorting] (not read; unverified).

[bulteau2012sidmaManuscript]: https://pagesperso.ls2n.fr/~fertin-g/PAPERS/TRANSPOSITIONS-SIDMA2012.pdf
[bulteau2010sorting]: https://arxiv.org/abs/1011.1157v1
[bulteau2012sorting]: https://doi.org/10.1137/110851390
