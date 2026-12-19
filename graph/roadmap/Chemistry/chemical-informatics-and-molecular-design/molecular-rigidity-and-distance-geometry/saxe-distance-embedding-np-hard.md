# Saxe NP-Hardness of Weighted Graph Embedding

Deciding whether a graph with positive integer edge weights can be placed in $\mathbb{R}^k$ so that every edge has exactly its prescribed length is NP-complete for $k=1$ and strongly NP-hard for every fixed $k\ge 1$.

For a fixed integer $k\ge 1$, the $k$-embeddability problem takes as input a finite simple graph $G=(V,E)$ and weights $w:E\to\mathbb{Z}_{>0}$, and asks whether there is $x:V\to\mathbb{R}^k$ with $\|x(u)-x(v)\|=w(uv)$ for every $uv\in E$.

**Theorem.**

1. $1$-embeddability, with weights in binary, is in NP and is NP-complete.
2. For every fixed $k\ge 1$, $k$-embeddability is strongly NP-hard: it remains NP-hard when the weights are bounded by a polynomial in $|V|$ (equivalently, written in unary).

## Context

This is the basic complexity theorem for the molecular distance geometry problem: reconstructing atomic coordinates from exact interatomic distances is intractable in general, even in one dimension. It motivates the special structure exploited by discretizable and bound-smoothing methods.

## Depends on

None.

## Proof depends on

None.

## Expansion

Membership for $k=1$: on each connected component a realization is fixed up to translation and reflection by the signs $x(v)-x(u)=\pm w(uv)$ along a spanning tree, so these signs form a certificate checked in polynomial time. Hardness for $k=1$ reduces Partition: the cycle with consecutive weights $a_1,\dots,a_m$ embeds in $\mathbb{R}$ exactly when signs $\varepsilon_i\in\{\pm1\}$ with $\sum_i\varepsilon_ia_i=0$ exist. Strong hardness uses a reduction from 3-SAT with rigid gadgets of small integer weights encoding truth values by reflections, and the gadgets are lifted to $\mathbb{R}^k$ by attaching rigid scaffolds that force the construction into a line. Needed sub-lemmas: the sign certificate for one-dimensional realizations, the Partition reduction, the 3-SAT gadget construction with polynomially bounded weights, and the dimension-lifting scaffold.

## Sources

- [L. Liberti, C. Lavor, N. Maculan, A. Mucherino, Euclidean distance geometry and applications, SIAM Review 56 (2014) 3-69, Sect. 2](https://doi.org/10.1137/120875909)
