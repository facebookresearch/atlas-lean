# Pseudoknot recurrence by isolated nodes

This page concerns arc diagrams with crossings, which model RNA structures with pseudoknots. It asks how the number of such diagrams on $n$ nodes with a given number of isolated nodes relates to the same counts on fewer nodes.

**Setting.** Arc diagrams on nodes $1,\dots,n$, $n \ge 1$, with no arc joining adjacent nodes model RNA structures beyond secondary structures. *Pseudoknot type.* $\mathcal P_n$ is the set of such diagrams in which each node is on at most one arc and arcs may cross (involutions of $[n]=\{1,\dots,n\}$ without transpositions $(i,i+1)$; a crossing is a $3412$ pattern). A node on no arc is isolated. $P(n,k)$ counts the diagrams in $\mathcal P_n$ with exactly $k$ isolated nodes.

**Theorem.** For $n\ge3$, with $P(n,k)=0$ for $k<0$ or $k>n$,

$$
P(n,k)=(k+1)P(n-1,k+1)+P(n-1,k-1)-P(n-2,k).
$$

## Expansion

For $P(n,k)$, diagrams split into three disjoint classes: the first node is isolated; the first node lies on an arc and the second node is free; neither of the first two nodes is isolated. Deleting or re-attaching the first node maps each class onto diagrams with $n-1$ or $n-2$ nodes, giving the three terms.

## Sources

- Juan B. Gil and Luis E. Lopez, "Enumeration of symmetric arc diagrams", arXiv (2022), Section 3 "Symmetric arc diagrams with crossings" (Theorem 3.2), <https://doi.org/10.48550/arXiv.2203.10589> Published version: Involve 16 (2023) 107-126, <https://doi.org/10.2140/involve.2023.16.107>.
