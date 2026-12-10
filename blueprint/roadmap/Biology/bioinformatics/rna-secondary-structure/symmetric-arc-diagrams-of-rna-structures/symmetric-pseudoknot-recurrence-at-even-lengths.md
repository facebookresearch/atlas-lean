# Symmetric pseudoknot recurrence at even lengths

This page concerns symmetric arc diagrams with crossings on an even number of nodes, which model RNA structures with pseudoknots that read the same from both ends. It asks how their number with a given number of isolated nodes relates to the same counts on fewer nodes.

**Setting.** Arc diagrams on nodes $1,\dots,m$, $m \ge 1$, with no arc joining adjacent nodes model RNA structures beyond secondary structures. *Pseudoknot type.* $\mathcal P_m$ is the set of such diagrams in which each node is on at most one arc and arcs may cross (involutions of $[m]=\{1,\dots,m\}$ without transpositions $(i,i+1)$). A node on no arc is isolated. The reverse complement of a permutation $\sigma$ of $[m]$ is the permutation $\sigma^{rc}$ with $\sigma^{rc}(i)=m+1-\sigma(m+1-i)$ for $i\in[m]$. A diagram is symmetric if its involution is invariant under reverse complement. $Q(m,k)$ counts symmetric diagrams in $\mathcal P_m$ with $k$ isolated nodes ($m\equiv k\pmod2$).

**Theorem.** For $n\ge3$ and $k$ even, with $Q(2n,k)=0$ for $k<0$ or $k>2n$,

$$
Q(2n,k)=(k+2)Q(2n-2,k+2)+Q(2n-2,k)+Q(2n-2,k-2)-Q(2n-4,k).
$$

## Expansion

The terms come from deleting or re-attaching the first node. For symmetric diagrams the same surgery is performed simultaneously at both ends, on the first and last nodes as a mirror pair, which changes the number of nodes by two.

## Sources

- Juan B. Gil and Luis E. Lopez, "Enumeration of symmetric arc diagrams", arXiv (2022), Section 3 "Symmetric arc diagrams with crossings" (Theorem 3.4), <https://doi.org/10.48550/arXiv.2203.10589> Published version: Involve 16 (2023) 107-126, <https://doi.org/10.2140/involve.2023.16.107>.
