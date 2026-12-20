# Uniform control of distance to cocycles on coset skeleta

For every integer $n\ge2$ there is a natural number $Q$ such that for each prime $p>Q$ there is a real $\eta>0$ with the following property. For every $k\ge2$ take $T=Y_{p,n,k}^{(n-1)}$, the $(n-1)$-skeleton of the cyclic transvection coset complex. For all integers $0\le i<n-1$ and all $\mathbb F_2$-valued $i$-cochains $f$ of $T$,

$$
\eta\min_{z\in Z^i(T)}\|f-z\|_T\le\|\delta_i f\|_T.
$$

Here $\delta_i$ sums over codimension-one subfaces modulo two, $Z^i(T)=\ker\delta_i$, and $\|\cdot\|_T$ measures support using a uniform $(n-1)$-face followed by a uniform subface of the required dimension. The minimum is over cocycles, not just coboundaries.

## Depends on

- [Prime number](../../../NumberTheory/primes-primality/prime-number.md)
- [Coset complexes from cyclic transvections](../coset-skeleta/cyclic-transvection-coset-complexes.md)
- [Pure weighted simplicial complexes and their face distributions](../local-spectral-high-dimensional-expanders/pure-weighted-complex.md)
- [Cochains and the coboundary operator over F₂](cochains-coboundary.md)
- [Coboundary expansion of a simplicial complex](coboundary-expansion.md)

## Proof depends on

None.

## Expansion

Separate the uniform bound for cochains on typed faces from the change to vertex labels and the comparison with the $(n-1)$-skeleton, as in `actual_uniform_cosystolic`.

## Sources

- [`UniformCosystolic`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Realization.lean#L658-L664) and [`actual_uniform_cosystolic`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Skeleton.lean#L325-L340).
- [Comparison with cochains on typed faces and transfer from the ambient complex](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Skeleton.lean#L277-L320).
- [Comparator record for `CoboundaryExpanders`](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2487-L2524), 10 October 2026, for the [enclosing theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Main.lean#L88-L112).
