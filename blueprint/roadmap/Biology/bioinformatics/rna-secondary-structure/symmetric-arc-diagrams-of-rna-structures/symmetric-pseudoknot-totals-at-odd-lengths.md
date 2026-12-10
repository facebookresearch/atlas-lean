# Symmetric pseudoknot totals at odd lengths

This page concerns symmetric arc diagrams with crossings, which model RNA structures with pseudoknots that read the same from both ends. It asks how the total number of such diagrams on an odd number of nodes relates to the totals on fewer nodes.

**Setting.** Arc diagrams on nodes $1,\dots,n$, $n \ge 1$, with no arc joining adjacent nodes model RNA structures beyond secondary structures. *Pseudoknot type.* $\mathcal P_n$ is the set of such diagrams in which each node is on at most one arc and arcs may cross (involutions of $[n]=\{1,\dots,n\}$ without transpositions $(i,i+1)$). A node on no arc is isolated. The reverse complement of a permutation $\sigma$ of $[n]$ is the permutation $\sigma^{rc}$ with $\sigma^{rc}(i)=n+1-\sigma(n+1-i)$ for $i\in[n]$. A diagram is symmetric if its involution is invariant under reverse complement. $Q(n,k)$ counts symmetric diagrams in $\mathcal P_n$ with $k$ isolated nodes ($n\equiv k\pmod2$), and $Q_n=\sum_kQ(n,k)$ is the number of symmetric diagrams in $\mathcal P_n$ ($1,1,2,3,5,11,16,43,\dots$).

**Proposition.** For $n\ge1$, $Q_{2n+1}=Q_{2n}+Q_{2n-1}$.

## Remarks

The source states this identity, its equation (3.3), without a range for $n$. It defines $Q(n,k)$ and $Q_n$ for $n \in \mathbb N$ (Section 3, p. 8), and its $\mathbb N$ starts at $1$ (it writes $\mathbb N_0$ when $0$ is included, as in Theorem 2.2), so (3.3) presupposes $n \ge 1$. Likewise its diagrams have $n \in \mathbb N$ nodes (Section 3). See the Expansion.

## Expansion

A symmetric odd diagram has an isolated middle node, whose two neighbors are either joined by a short arc or not.

Derived here, not stated in the source: at $n = 0$, (3.3) would read $Q_1 = Q_0 + Q_{-1}$, which names $Q_{-1}$ and $Q_0$, terms the setting does not define.

## Sources

- Juan B. Gil and Luis E. Lopez, "Enumeration of symmetric arc diagrams", arXiv (2022), Section 3 "Symmetric arc diagrams with crossings" (equation (3.3) on p. 8), <https://doi.org/10.48550/arXiv.2203.10589> Published version: Involve 16 (2023) 107-126, <https://doi.org/10.2140/involve.2023.16.107>.
