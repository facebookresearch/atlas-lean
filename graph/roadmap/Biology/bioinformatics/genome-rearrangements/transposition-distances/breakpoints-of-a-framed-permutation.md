# Breakpoints of a framed permutation

Let $n\ge 1$ and let $\pi$ permute $\{0,\ldots,n\}$ with $\pi(0)=0$ and $\pi(n)=n$. The pair of positions $(x-1,x)$, for $1\le x\le n$, is an *adjacency* if $\pi(x)=\pi(x-1)+1$ and a *breakpoint* otherwise. The breakpoint count is

$$
d_b(\pi)=\bigl|\{x\in\{1,\ldots,n\}:\pi(x)\ne\pi(x-1)+1\}\bigr|.
$$

## Depends on

- [Well-formed instances of SORTING BY TRANSPOSITIONS](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/well-formed-8.md): the permutation and its fixed endpoints, without a move budget.

## Proof depends on

None.

## Sources

- [Laurent Bulteau, Guillaume Fertin and Irena Rusu, *Sorting by Transpositions is Difficult*, author-hosted manuscript for *SIAM Journal on Discrete Mathematics* (2012)][bulteau2012sidmaManuscript], §1.1, opening permutation convention and Definition 1.4.
- Earlier preprint: [Laurent Bulteau, Guillaume Fertin and Irena Rusu, *Sorting by Transpositions is Difficult*, arXiv:1011.1157v1 (2010)][bulteau2010sorting], §1.1, permutation convention on p. 2 and Definition 2 on p. 3.
- Publisher’s edition: [Laurent Bulteau, Guillaume Fertin and Irena Rusu, *Sorting by Transpositions is Difficult*, *SIAM Journal on Discrete Mathematics* 26(3) (2012)][bulteau2012sorting] (not read; unverified).

[bulteau2012sidmaManuscript]: https://pagesperso.ls2n.fr/~fertin-g/PAPERS/TRANSPOSITIONS-SIDMA2012.pdf
[bulteau2010sorting]: https://arxiv.org/abs/1011.1157v1
[bulteau2012sorting]: https://doi.org/10.1137/110851390
