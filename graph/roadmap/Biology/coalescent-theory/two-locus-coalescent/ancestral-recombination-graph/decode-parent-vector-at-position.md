# Covering records recover the parent vector at a position

Let $L>0$. For each $x\in[0,L)$, let $\pi_x$ be a sparse parent vector on the same finite label universe $V$ and sample set. Let $R$ be a finite table of grouped coalescence records for this family. Assume that for each position $x$ and each $w\in V$ with a child in the tree at $x$, exactly one row with parent $w$ satisfies $\ell\le x<r$. At any fixed $x\in[0,L)$, start with the zero vector on $V$ and, for each row $(\ell,r,w,C)$ with $\ell\le x<r$, set the entry for every $u\in C$ to $w$. The resulting vector is $\pi_x$, independently of the order of the covering rows.

## Depends on

- [Sparse parent vector of a local tree](sparse-parent-vector-for-local-tree.md)
- [Grouped coalescence record on a genomic interval](grouped-interval-coalescence-record.md)

## Proof depends on

None.

## Sources

- J. Kelleher, A. M. Etheridge and G. McVean, "Efficient Coalescent Simulation and Genealogical Analysis for Large Sample Sizes", PLoS Computational Biology 12(5) (2016), e1004842, doi:10.1371/journal.pcbi.1004842, “Generating trees,” p. 12 (single-position reconstruction) and p. 13 (extension beyond binary trees).
