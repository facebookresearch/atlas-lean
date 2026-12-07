# Recurrences for odd symmetric Motzkin diagrams

This page is about symmetric arc diagrams of Motzkin type with an odd number of nodes. It asks how their numbers can be computed from smaller cases and from the Motzkin numbers.

**Setting.** Let $[n]=\{1,\dots,n\}$. A Motzkin-type diagram on $n$ nodes is a noncrossing arc diagram on nodes $1,\dots,n$ with no arc joining adjacent nodes, in which nonnesting arcs may share an endpoint; equivalently a noncrossing partition of $[n]$ with no block containing consecutive integers. For each integer $m\ge1$ let $M_m$ denote the number of these diagrams on $m$ nodes ($M_1=M_2=1, M_3=2, M_4=4, M_5=9, M_6=21,\dots$, i.e. the shifted Motzkin number usually indexed $M_{m-1}$); these diagrams correspond bijectively, preserving symmetry, to Motzkin paths with $m-1$ steps. A diagram on $n$ nodes is **symmetric** if its partition equals its complement, obtained by replacing each $i$ by $n+1-i$ in every block, i.e. the diagram equals its mirror image. For each integer $m\ge0$ let $L_m$ be the number of symmetric such diagrams on $m$ nodes.

**Notation.** For $n\ge1$, $L_{2n-1}$ is the number $L_m$ of symmetric Motzkin-type diagrams on $m=2n-1$ nodes. The numbers $a_0,a_1,\dots$ are given by $a_0=1$ and $a_n=L_{2n-1}$ for $n\ge1$, so $a_{n+1}=L_{2n+1}$, and $a_{n-1-j}$ is the number $a_m$ for $m=n-1-j$. $M_{j+1}$ and $M_n$ are the numbers $M_m$ for $m=j+1$ and $m=n$. $\sum_{j=0}^{n-1}$ is the sum over all integers $j$ with $0\le j\le n-1$.

**Theorem.** With $a_0=1$ and $a_n=L_{2n-1}$, one has $a_n=\sum_{j=0}^{n-1}M_{j+1}a_{n-1-j}$ and $a_{n+1}=3a_n-M_n$ for $n\ge 1$ (Theorem 4.4).

## Depends on

None.

## Proof depends on

- [Recurrence for symmetric Motzkin arc diagrams](recurrence-for-symmetric-motzkin-arc-diagrams.md)

## Expansion

For Motzkin diagrams the bijection to Motzkin paths sends symmetric diagrams to palindromic paths, which are determined by their left factors.

## Sources

- Juan B. Gil and Luis E. Lopez, "Enumeration of symmetric arc diagrams", arXiv (2022), Section 4 "Symmetric arc diagrams of Motzkin type", Theorem 4.4, <https://doi.org/10.48550/arXiv.2203.10589> Published version: Involve 16 (2023) 107-126, <https://doi.org/10.2140/involve.2023.16.107>.
