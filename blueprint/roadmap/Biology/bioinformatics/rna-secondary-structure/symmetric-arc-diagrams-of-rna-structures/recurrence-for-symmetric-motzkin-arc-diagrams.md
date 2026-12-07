# Recurrence for symmetric Motzkin arc diagrams

This page is about arc diagrams of Motzkin type, in which arcs may share an endpoint, that equal their own mirror image. It asks how the number of such symmetric diagrams on $n$ nodes can be computed from the numbers for shorter lengths.

**Setting.** Let $[n]=\{1,\dots,n\}$. A Motzkin-type diagram on $n$ nodes is a noncrossing arc diagram on nodes $1,\dots,n$ with no arc joining adjacent nodes, in which nonnesting arcs may share an endpoint; equivalently a noncrossing partition of $[n]$ with no block containing consecutive integers. For each integer $m\ge1$ let $M_m$ denote the number of these diagrams on $m$ nodes ($M_1=M_2=1, M_3=2, M_4=4, M_5=9, M_6=21,\dots$, i.e. the shifted Motzkin number usually indexed $M_{m-1}$). A diagram on $n$ nodes is **symmetric** if its partition equals its complement, obtained by replacing each $i$ by $n+1-i$ in every block, i.e. the diagram equals its mirror image. For each integer $m\ge0$ let $L_m$ be the number of symmetric such diagrams on $m$ nodes, with $L_0=1$ for the empty diagram.

**Notation.** Below, $n>4$ is the number of nodes. $L_{n-2}$ is the number $L_m$ for $m=n-2$, and $L_{n+2-2j}$ is the number $L_m$ for $m=n+2-2j$. $M_{j-2}$ is the number $M_m$ for $m=j-2$. $\lfloor x\rfloor$ is the greatest integer that is at most $x$, and $\sum_{j=3}^{\lfloor(n+1)/2\rfloor}$ is the sum over all integers $j$ with $3\le j\le\lfloor(n+1)/2\rfloor$.

**Theorem.** With $L_0=L_1=L_2=1$ and $L_3=L_4=2$, $L_n=2L_{n-2}+\sum_{j=3}^{\lfloor(n+1)/2\rfloor}M_{j-2}L_{n+2-2j}\qquad(n>4)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

A symmetric diagram is determined by its left half together with the arcs crossing the middle, which must be nested and centered.

## Sources

- Juan B. Gil and Luis E. Lopez, "Enumeration of symmetric arc diagrams", arXiv (2022), Section 4 "Symmetric arc diagrams of Motzkin type", Theorem 4.2, <https://doi.org/10.48550/arXiv.2203.10589> Published version: Involve 16 (2023) 107-126, <https://doi.org/10.2140/involve.2023.16.107>.
