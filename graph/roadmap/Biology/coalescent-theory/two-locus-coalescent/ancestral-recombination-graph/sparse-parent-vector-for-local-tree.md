# Sparse parent vector of a local tree

Let $n\ge 1$ be an integer, let $S=\{1,\ldots,n\}$, and let $V$ be a finite set of positive integer labels containing $S$. Take a connected acyclic graph on $A\subseteq V$ with a distinguished root $a$. For each $u\in A\setminus\{a\}$, its parent is the next vertex on the unique path from $u$ to $a$. Assume that the vertices with no children are exactly $S$. The sparse parent vector is the map $\pi:V\to V\cup\{0\}$ that sends each nonroot vertex in $A$ to its parent and takes value $0$ at $a$ and at every label in $V\setminus A$. The sentinel $0$ is not a vertex.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Kelleher, A. M. Etheridge and G. McVean, "Efficient Coalescent Simulation and Genealogical Analysis for Large Sample Sizes", PLoS Computational Biology 12(5) (2016), e1004842, doi:10.1371/journal.pcbi.1004842, “Hudson’s algorithm with sparse trees,” pp. 4–5 and Figure 1.
