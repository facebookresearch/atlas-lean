# Semple-Steel cyclic permutations and tree length

For a weighted phylogenetic tree, the length of a circular tour visiting the leaves in an order induced by a planar embedding equals twice the tree length, and these are exactly the shortest tours; averaging over orders yields Pauplin's formula.

Let $T$ be a phylogenetic $X$-tree with positive edge lengths, $n=\lvert X\rvert\ge3$, and tree metric $d$, and let $L(T)$ be the sum of its edge lengths. A circular ordering $(x_1,\dots,x_n)$ of $X$ is compatible with $T$ if it is the cyclic order of leaves met in some planar embedding of $T$.

**Theorem (Semple–Steel, 2004).** Under the hypotheses above, for every circular ordering compatible with $T$, and with indices modulo $n$,

$$
\sum_{i=1}^{n}d(x_i,x_{i+1})=2L(T),\qquad\text{and}\qquad \sum_{i=1}^{n}d(y_i,y_{i+1})>2L(T)\ \text{for every incompatible ordering }(y_i).
$$

Averaging the identity over all compatible orderings of a binary tree gives Pauplin's formula $L(T)=\sum_{x<y}2^{1-\tau(x,y)}d(x,y)$, where $\tau(x,y)$ is the number of edges on the path from $x$ to $y$.

## Depends on

- [The balanced minimum-evolution length of a tree metric is the tree length](../../distance-methods/pauplin-s-formula-and-balanced-minimum-evolution/bme-length-eq-length.md)

## Proof depends on

- [The balanced minimum-evolution length of a tree metric is the tree length](../../distance-methods/pauplin-s-formula-and-balanced-minimum-evolution/bme-length-eq-length.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Circular orderings of leaves induced by planar embeddings.
2. Tour length equals twice the tree length for compatible orderings.
3. Averaging over circular orders and Pauplin coefficients.

## Sources

- [C. Semple and M. Steel, *Cyclic permutations and evolutionary trees*, Advances in Applied Mathematics (2004)](https://doi.org/10.1016/s0196-8858(03)00098-8)
