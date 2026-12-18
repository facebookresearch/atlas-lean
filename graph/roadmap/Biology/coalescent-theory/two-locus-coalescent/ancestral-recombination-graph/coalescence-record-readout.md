# Locuswise readout of binary coalescence records

Let $T$ be a finite table of binary coalescence records on $m$ sites, with sample labels $1,\ldots,n$. At an integer site $0\le x<m$, select exactly the rows $(\ell,r,w,(u,v),t)$ satisfying $\ell\le x<r$. Each selected row assigns parent $w$ to children $u$ and $v$. If these assignments give no child two distinct parents, the marginal parent array has indices $1,\ldots,U$, where $U$ is the largest of the sample labels and all node labels in $T$. The entry for each assigned child is its parent label; every other entry is $0$. The nodes represented at $x$ are the sample labels and the labels appearing as parents or children in the selected rows. Unused array indices do not represent additional roots.

## Depends on

- [Ancestral segment state in Hudson’s algorithm](ancestral-segment-state.md)
- [Common-ancestor update of ancestral segments](common-ancestor-segment-update.md)

## Proof depends on

None.

## Sources

- J. Kelleher, A. M. Etheridge and G. McVean, “Efficient Coalescent Simulation and Genealogical Analysis for Large Sample Sizes,” PLoS Computational Biology 12 (2016), e1004842, doi:10.1371/journal.pcbi.1004842, “Hudson’s algorithm with sparse trees,” p. 4, “Tree sequences,” p. 9, and “Generating trees,” p. 12.
