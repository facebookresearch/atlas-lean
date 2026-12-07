# Odd symmetric Motzkin diagrams and ternary words

This page is about symmetric arc diagrams of Motzkin type with an odd number of nodes. It asks how their number compares with the number of base-3 numbers whose digit sum equals their number of digits.

**Setting.** Let $[n]=\{1,\dots,n\}$. A Motzkin-type diagram on $n$ nodes is a noncrossing arc diagram on nodes $1,\dots,n$ with no arc joining adjacent nodes, in which nonnesting arcs may share an endpoint; equivalently a noncrossing partition of $[n]$ with no block containing consecutive integers. These diagrams correspond bijectively, preserving symmetry, to Motzkin paths with $n-1$ steps. A diagram on $n$ nodes is **symmetric** if its partition equals its complement, obtained by replacing each $i$ by $n+1-i$ in every block, i.e. the diagram equals its mirror image. For each integer $m\ge0$ let $L_m$ be the number of symmetric such diagrams on $m$ nodes.

**Notation.** Let $n$ be a positive integer. $L_{2n-1}$ is the number $L_m$ of symmetric Motzkin-type diagrams on $m=2n-1$ nodes. A base-$3$ number with $n$ digits is a string $d_1d_2\cdots d_n$ of digits from $\{0,1,2\}$ whose first digit $d_1$ is not $0$, and its digit sum is $d_1+d_2+\cdots+d_n$.

**Theorem.** $L_{2n-1}$ equals the number of base-$3$ numbers with $n$ digits and digit sum $n$ (Theorem 4.6).

## Depends on

None.

## Proof depends on

None.

## Expansion

For Motzkin diagrams the bijection to Motzkin paths sends symmetric diagrams to palindromic paths, which are determined by their left factors; encoding steps by digits $2,1,0$ maps left factors to ternary numbers, and a further rearrangement gives the digit-sum characterization.

## Sources

- Juan B. Gil and Luis E. Lopez, "Enumeration of symmetric arc diagrams", arXiv (2022), Section 4 "Symmetric arc diagrams of Motzkin type", Theorem 4.6, <https://doi.org/10.48550/arXiv.2203.10589> Published version: Involve 16 (2023) 107-126, <https://doi.org/10.2140/involve.2023.16.107>.
