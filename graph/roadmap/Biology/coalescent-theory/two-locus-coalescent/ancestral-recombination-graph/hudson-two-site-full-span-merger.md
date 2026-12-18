# A full-span Hudson merger records the same coalescence at both sites

In Hudson’s segment algorithm at sites $0$ and $1$, suppose there are $k\geq2$ extant ancestors and each carries exactly one segment spanning $[0,2)$. At a common-ancestor event at time $s$, let $u$ and $v$ be the distinct node labels of the two merging segments, and let $w$ be the new parent label. The merger records a single coalescence over $[0,2)$ with children $u,v$, parent $w$, and time $s$. If $k>2$, the merged ancestor carries the single segment $[0,2)$ with label $w$; if $k=2$, both sites are complete and no segment is retained.

## Depends on

- [msprime's segment representation of Hudson's algorithm](msprime-algorithm-refinement.md)
- [Available recombination links at two sites](hudson-two-site-available-links.md)

## Proof depends on

None.

## Sources

- J. Kelleher, A. M. Etheridge and G. McVean, "Efficient Coalescent Simulation and Genealogical Analysis for Large Sample Sizes", PLOS Computational Biology 12(5):e1004842 (2016), doi:10.1371/journal.pcbi.1004842, Methods, Efficient coalescent simulation, “Hudson’s algorithm with sparse trees,” pp. 5–6 (exactly overlapping segments and the test for a completed marginal tree).
