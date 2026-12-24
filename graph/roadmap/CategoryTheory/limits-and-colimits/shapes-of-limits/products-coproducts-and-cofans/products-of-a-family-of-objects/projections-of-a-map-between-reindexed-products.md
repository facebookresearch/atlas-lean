# Projections of a map between reindexed products

Let $(X_i)_{i\in I}$ and $(Y_j)_{j\in J}$ be families of objects in a category with [products of these two families](existence-of-an-indexed-product.md). Write $\pi_i^X$ and $\pi_j^Y$ for the respective projections. Let $p:J\to I$ be any function and let $q_j:X_{p(j)}\to Y_j$ be a morphism for each $j\in J$.

The induced map $F:\prod_{i\in I}X_i\to\prod_{j\in J}Y_j$ satisfies, for each $j\in J$,

$$
\pi_j^Y\circ F=q_j\circ\pi_{p(j)}^X.
$$

The function $p$ need not be injective or surjective. If $J$ is empty, there are no projection identities to check.

Source: Mathlib, [`CategoryTheory.Limits.Pi.map'_comp_π`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Products.lean#L297-L299 "CategoryTheory.Limits.Pi.map'_comp_π").
