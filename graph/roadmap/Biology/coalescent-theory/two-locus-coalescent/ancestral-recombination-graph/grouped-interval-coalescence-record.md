# Grouped coalescence record on a genomic interval

Let $L>0$ and let $\pi_x$ be the sparse parent vector of the local tree at each real position $x\in[0,L)$, with the same finite label universe $V$ and sample set at every position. A topological grouped coalescence record is a tuple $(\ell,r,w,C)$, where $0\le\ell<r\le L$, $w\in V$, and $C$ is a nonempty subset of $V$. It records one parent and its full child set: for every $x\in[\ell,r)$, $C=\{u\in V:\pi_x(u)=w\}$. The ordering of the children in a stored list does not change the recorded child set.

## Depends on

- [Sparse parent vector of a local tree](sparse-parent-vector-for-local-tree.md)

## Proof depends on

None.

## Sources

- J. Kelleher, A. M. Etheridge and G. McVean, "Efficient Coalescent Simulation and Genealogical Analysis for Large Sample Sizes", PLoS Computational Biology 12(5) (2016), e1004842, doi:10.1371/journal.pcbi.1004842, “Tree sequences,” pp. 9–10 and Figure 4; “Generating trees,” p. 12.
