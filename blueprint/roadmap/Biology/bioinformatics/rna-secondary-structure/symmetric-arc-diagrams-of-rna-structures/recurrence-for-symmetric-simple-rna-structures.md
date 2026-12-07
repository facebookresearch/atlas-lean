# Recurrence for symmetric simple RNA structures

This page is about simple RNA secondary structures that equal their own mirror image. It asks how the number of such symmetric structures on $n$ nucleotides can be computed from the numbers for shorter lengths.

**Setting.** A simple RNA secondary structure on $n$ nucleotides is a noncrossing arc diagram on nodes $1,\dots,n$ in which each node lies on at most one arc and no arc joins adjacent nodes; equivalently a $3412$-avoiding involution of $[n]=\{1,\dots,n\}$ with no transposition $(i,i+1)$. For each integer $m\ge0$ let $S_m$ be the number of simple RNA secondary structures on $m$ nodes, with $S_0=1$ for the empty structure; $S_1,S_2,\dots$ are $1,1,2,4,8,17,37,\dots$, and they satisfy Waterman's recursion $S_m=S_{m-1}+\sum_{j=3}^mS_{j-2}S_{m-j}$ for $m\ge3$ with $S_0=S_1=S_2=1$. A diagram on $n$ nodes is **symmetric** if its involution $\sigma$ is invariant under the reverse complement $\sigma^{rc}(i)=n+1-\sigma(n+1-i)$, i.e. the diagram equals its mirror image. For each integer $m\ge0$ let $R_m$ be the number of symmetric simple structures on $m$ nodes, with $R_0=1$ for the empty structure; $R_1,R_2,\dots$ are $1,1,2,2,4,5,9,12,21,29,\dots$.

**Notation.** Below, $n\ge6$ is the number of nodes. $R_{n-2}$ is the number $R_m$ for $m=n-2$, and $R_{n-2j}$ is the number $R_m$ for $m=n-2j$. $S_{j-2}$ is the number $S_m$ for $m=j-2$. $\lfloor x\rfloor$ is the greatest integer that is at most $x$, and $\sum_{j=3}^{\lfloor n/2\rfloor}$ is the sum over all integers $j$ with $3\le j\le\lfloor n/2\rfloor$.

**Theorem.** With $R_0=R_1=R_2=1$, $R_3=R_4=2$ and $R_5=4$, $R_n=2R_{n-2}+\sum_{j=3}^{\lfloor n/2\rfloor}S_{j-2}R_{n-2j}\qquad(n\ge6)$.

## Depends on

- [Waterman's recursion](../mccaskill-partition-function-for-rna-folding/waterman-number.md)

## Proof depends on

None.

## Expansion

A symmetric diagram is determined by its left half together with the arcs crossing the middle, which must be nested and centered. For $R_n$, either the first and last nodes are both isolated ($R_{n-2}$ ways), or they are joined by an arc ($R_{n-2}$ ways), or node $1$ is joined to some node $j\ge3$ in the left half: then any structure of length $j-2$ sits under that arc, its mirror image sits under the mirror arc, and any symmetric structure of length $n-2j$ fills the middle.

## Sources

- Juan B. Gil and Luis E. Lopez, "Enumeration of symmetric arc diagrams", arXiv (2022), Section 2 "Symmetric noncrossing arc diagrams", Theorem 2.2, <https://doi.org/10.48550/arXiv.2203.10589> Published version: Involve 16 (2023) 107-126, <https://doi.org/10.2140/involve.2023.16.107>.
