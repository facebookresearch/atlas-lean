# Exactness of the infinite coset complex in positive degrees

For every integer $n\ge2$ there is a natural number $Q$ such that the following holds for every prime $p>Q$. Use the polynomial matrix group $U$ and subgroups $H_0,\ldots,H_n$ of the cyclic transvection construction, before reduction. The vertices are the pairs $(c,gH_c)$ with $0\le c\le n$ and $g\in U$. A face consists of distinct types with a common representative $g$.

Let $C_j$ be the vector space of finitely supported $\mathbb F_2$-valued functions on the faces with $j+1$ vertices. For $j\ge1$, the linear map $\partial_j:C_j\to C_{j-1}$ takes a basis face to the sum of the faces obtained by deleting one vertex. Then

$$
\operatorname{im}\partial_{j+1}=\ker\partial_j\qquad (0<j<n-1).
$$

## Depends on

- [Prime number](../../../NumberTheory/primes-primality/prime-number.md)
- [Coset complexes from cyclic transvections](../coset-skeleta/cyclic-transvection-coset-complexes.md)

## Proof depends on

None.

## Expansion

Separate the identification with the opposition subcomplex and the exactness bound at codistance zero used in `uniform_infinite_coset_exact`.

## Sources

- [Typed faces](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Cosets.lean#L14-L22), [complex](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Cosets.lean#L380-L384), [chains and deletion boundary](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Chains.lean#L105-L119) and [degree convention](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Chains.lean#L205-L212).
- [`uniform_infinite_coset_exact` and `uniform_infinite_coset_positive`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Geometry/Coboundary/LatticeCones.lean#L839-L874).
- [Comparator record for `CoboundaryExpanders`](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2487-L2524), 10 October 2026, for the [enclosing theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Main.lean#L88-L112).
