# Parity recurrences for symmetric RNA structures

This page is about the numbers of symmetric simple RNA secondary structures of odd and of even length. It asks how the number for one length follows from the numbers for the two lengths just below it.

**Setting.** A simple RNA secondary structure on $n$ nucleotides is a noncrossing arc diagram on nodes $1,\dots,n$ in which each node lies on at most one arc and no arc joins adjacent nodes; equivalently a $3412$-avoiding involution of $[n]=\{1,\dots,n\}$ with no transposition $(i,i+1)$. For each integer $m\ge0$ let $S_m$ be the number of simple RNA secondary structures on $m$ nodes, with $S_0=1$ for the empty structure; $S_1,S_2,\dots$ are $1,1,2,4,8,17,37,\dots$, and they satisfy Waterman's recursion $S_m=S_{m-1}+\sum_{j=3}^mS_{j-2}S_{m-j}$ for $m\ge3$ with $S_0=S_1=S_2=1$. A diagram on $n$ nodes is **symmetric** if its involution $\sigma$ is invariant under the reverse complement $\sigma^{rc}(i)=n+1-\sigma(n+1-i)$, i.e. the diagram equals its mirror image. For each integer $m\ge0$ let $R_m$ be the number of symmetric simple structures on $m$ nodes, with $R_0=1$ for the empty structure; $R_1,R_2,\dots$ are $1,1,2,2,4,5,9,12,21,29,\dots$.

**Notation.** $\mathbb N$ is the set of positive integers, and $n\in\mathbb N$. $R_{2n+1}$, $R_{2n}$, $R_{2n-1}$ and $R_{2n-2}$ are the numbers $R_m$ for $m=2n+1$, $m=2n$, $m=2n-1$ and $m=2n-2$. $S_{n-1}$ is the number $S_m$ for $m=n-1$.

**Proposition.** For $n\in\mathbb N$, $R_{2n+1}=R_{2n}+R_{2n-1}$ and $R_{2n}=R_{2n-1}+R_{2n-2}-S_{n-1}$.

## Depends on

- [Waterman's recursion](../mccaskill-partition-function-for-rna-folding/waterman-number.md)

## Proof depends on

None.

## Expansion

A symmetric diagram is determined by its left half together with the arcs crossing the middle, which must be nested and centered. The odd-length identity removes the isolated middle node or the short arc around it.

## Sources

- Juan B. Gil and Luis E. Lopez, "Enumeration of symmetric arc diagrams", arXiv (2022), Section 2 "Symmetric noncrossing arc diagrams", Proposition 2.4, <https://doi.org/10.48550/arXiv.2203.10589> Published version: Involve 16 (2023) 107-126, <https://doi.org/10.2140/involve.2023.16.107>.
