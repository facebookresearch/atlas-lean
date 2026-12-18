# Removing outgoing records before inserting incoming records gives the next parent vector

Let $L>0$, and let $\pi_z$ for $z\in[0,L)$ be sparse parent vectors on a common finite label universe $V$ and sample set. Let $R$ be a finite table of grouped coalescence records for these vectors. Assume that for every $z$ and every $w\in V$ with a child at $z$, exactly one row with parent $w$ satisfies $\ell\le z<r$. Take $0\le y<x<L$ such that no row has an endpoint strictly between $y$ and $x$. Starting from $\pi_y$, set to $0$ every child entry in each row with $r=x$. Then, for each row $(\ell,r,w,C)$ with $\ell=x$, set every entry indexed by $C$ to $w$. The vector after both batches is $\pi_x$; no rooted-tree condition is imposed on the vector between the batches.

## Depends on

- [Sparse parent vector of a local tree](sparse-parent-vector-for-local-tree.md)
- [Grouped coalescence record on a genomic interval](grouped-interval-coalescence-record.md)

## Proof depends on

- [Covering records recover the parent vector at a position](decode-parent-vector-at-position.md)

## Sources

- J. Kelleher, A. M. Etheridge and G. McVean, "Efficient Coalescent Simulation and Genealogical Analysis for Large Sample Sizes", PLoS Computational Biology 12(5) (2016), e1004842, doi:10.1371/journal.pcbi.1004842, “Tree sequences,” Figure 4 and the boundary update on pp. 10–11; “Generating trees,” Algorithm T, steps T2–T4, and the extension beyond binary trees, p. 13.
