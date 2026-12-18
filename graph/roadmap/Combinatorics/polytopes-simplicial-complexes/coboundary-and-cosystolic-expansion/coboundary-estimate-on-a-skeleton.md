# Coboundary estimate on a skeleton

Let $Y$ be a finite pure $n$-dimensional simplicial complex with at least one $n$-face. Let $0\le i<s\le n$ be integers and $M,\eta$ real with $\eta\ge0$. Suppose each $s$-face lies in at least one and at most $M$ faces of dimension $n$. Put $X=Y^{(s)}$, the subcomplex of faces of size at most $s+1$.

For $T=Y$ or $X$, use $\mathbb F_2$ cochains with coboundary $\delta$ given by summing over codimension-one subfaces. Write $Z^i(T)=\ker\delta_i$ and take $B^i(T)$ to be the preceding coboundary image, with constants in degree zero. The norm $\|f\|_T$ is the probability of nonzero value on a uniformly chosen face of the cochain degree inside a uniformly chosen top face of $T$. Set $d_T(f,A)=\min_{a\in A}\|f-a\|_T$ for nonempty $A$ of the same degree.

Assume $Z^i(Y)=B^i(Y)$ and, for every $i$-cochain $f$ on $Y$,

$$
\eta\,d_Y(f,Z^i(Y))\le\|\delta_i f\|_Y.
$$

Then every $i$-cochain $g$ on $X$ satisfies

$$
\frac{\eta}{M}\,d_X(g,B^i(X))\le\|\delta_i g\|_X.
$$

## Depends on

- [Finite abstract simplicial complex](../rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Pure weighted simplicial complexes and their face distributions](../local-spectral-high-dimensional-expanders/pure-weighted-complex.md)
- [Cochains and the coboundary operator over F₂](cochains-coboundary.md)
- [Coboundary expansion of a simplicial complex](coboundary-expansion.md)

## Proof depends on

- [Reduced coboundaries under restriction to a skeleton](reduced-coboundaries-on-a-skeleton.md)

## Expansion

Give the norm and distance comparisons for the two choices of top dimension in `skeleton_norm_comparison` and `skeleton_distance_comparison`.

## Sources

- [Weights, norms and cochain spaces](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Complex.lean#L38-L79), [attainment of distance](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Complex.lean#L202-L211) and [`skeleton_expansion`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Complex.lean#L699-L712).
- [Norm and distance comparisons and `skeleton_expansion_on_common_cochains`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Complex.lean#L513-L574).
- [Comparator record for `CoboundaryExpanders`](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2487-L2524), 10 October 2026, for the [enclosing theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Main.lean#L88-L112).
