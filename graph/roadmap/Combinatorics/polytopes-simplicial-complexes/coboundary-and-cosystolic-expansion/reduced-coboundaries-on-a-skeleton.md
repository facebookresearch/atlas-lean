# Reduced coboundaries under restriction to a skeleton

Let $Y$ be a finite abstract simplicial complex with all its vertex singletons and the empty face. No purity is required. For $s\ge0$, let $Y^{(s)}$ retain precisely the faces of size at most $s+1$. For $0\le i\le s$, identify the $\mathbb F_2$-valued functions on the $(i+1)$-element faces of $Y$ and $Y^{(s)}$ by the identity on faces. Denote this linear identification by $R_i$.

For $i<s$ the coboundary, which sums over codimension-one subfaces modulo two, satisfies

$$
\delta_i^{Y^{(s)}} R_i=R_{i+1}\delta_i^Y.
$$

For every $i\le s$ with $i\ge0$, the same identification satisfies

$$
R_i(B^i(Y))=B^i(Y^{(s)}),
$$

where $B^0$ consists of constant functions and $B^i$ for $i>0$ is the image of $\delta_{i-1}$. These statements include empty face sets in a given degree.

## Depends on

- [Finite abstract simplicial complex](../rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Cochains and the coboundary operator over F₂](cochains-coboundary.md)

## Proof depends on

None.

## Sources

- [Labelled faces](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Complex.lean#L19-L32), [cochains and reduced coboundaries](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Complex.lean#L48-L66) and [skeleton](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Complex.lean#L576-L588).
- [`skeletonCochainEquiv`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Complex.lean#L622-L638), [`skeleton_coboundary`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Complex.lean#L653-L662) and [`skeleton_coboundaries`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Complex.lean#L679-L697).
- [Comparator record for `CoboundaryExpanders`](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2487-L2524), 10 October 2026, for the [enclosing theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Main.lean#L88-L112).
