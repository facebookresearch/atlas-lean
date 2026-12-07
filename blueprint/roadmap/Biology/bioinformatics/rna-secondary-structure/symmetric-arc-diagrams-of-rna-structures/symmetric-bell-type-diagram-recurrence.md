# Symmetric Bell-type diagram recurrence

This page concerns symmetric arc diagrams of Bell type, which model RNA structures with pseudoknots and base triples. It asks how the number of such diagrams on $n$ nodes with a given number of arc-connected components relates to the counts on $n-2$ nodes, and what the boundary counts are.

**Setting.** Arc diagrams on nodes $1,\dots,n$, $n \ge 1$, with no arc joining adjacent nodes model RNA structures beyond secondary structures. *Bell type (base triples).* $\mathcal B_n$ is the set of such diagrams in which arcs may cross and nonnesting arcs may share a node, i.e. set partitions of $[n]=\{1,\dots,n\}$ with no block containing consecutive integers. Such a diagram splits into arc-connected components (the blocks): a single node, a single arc, and every subdiagram of consecutive arcs joined by nodes is arc-connected. The complement of a partition of $[n]$ replaces $j$ by $n+1-j$ within each block. A diagram is symmetric if the partition is self-complementary under $j\mapsto n+1-j$. $A(n,k)$ counts symmetric diagrams in $\mathcal B_n$ with $k+1$ arc-connected components. $\lfloor x\rfloor$ is the largest integer at most $x$.

**Theorem.** For $n\ge5$ and $2\le k\le n-3$,

$$
A(n,k)=k\,A(n-2,k)+A(n-2,k-1)+A(n-2,k-2),
$$

with $A(n,1)=1$, $A(n,n-1)=1$ and $A(n,n-2)=\lfloor(n-1)/2\rfloor$ for $n>1$. The totals $A_n=\sum_kA(n,k)$ begin $1,1,2,3,7,12,31,59,164,\dots$.

## Expansion

For Bell-type diagrams the classes are: first and last nodes isolated; first and last nodes joined by a single arc; first node joined to a node other than the last.

## Sources

- Juan B. Gil and Luis E. Lopez, "Enumeration of symmetric arc diagrams", arXiv (2022), Section 5 "Symmetric arc diagrams of Bell type" (Theorem 5.1, with the values of $A(n,1)$, $A(n,n-1)$ and $A(n,n-2)$ and the totals $A_n$), <https://doi.org/10.48550/arXiv.2203.10589> Published version: Involve 16 (2023) 107-126, <https://doi.org/10.2140/involve.2023.16.107>.
