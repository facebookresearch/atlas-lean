# Exactness of the infinite coset complex in degree zero

Let $n\ge2$ be an integer and $p$ a prime. Use the polynomial matrix group $U$ and subgroups $H_0,\ldots,H_n$ of the cyclic transvection construction, before reduction. The vertices are the pairs $(c,gH_c)$ with $0\le c\le n$ and $g\in U$. A face consists of distinct types with a common representative $g$.

Let $C_0$ and $C_1$ be the vector spaces of finitely supported $\mathbb F_2$-valued functions on the vertices and on the faces with two vertices. Let $\partial_1:C_1\to C_0$ take a basis face to the sum of its two vertices, and let $\varepsilon:C_0\to\mathbb F_2$ be the sum of the coefficients. Then

$$
\operatorname{im}\partial_1=\ker\varepsilon.
$$

## Depends on

- [Prime number](../../../NumberTheory/primes-primality/prime-number.md)
- [Coset complexes from cyclic transvections](../coset-skeleta/cyclic-transvection-coset-complexes.md)

## Proof depends on

None.

## Expansion

Separate the generation of $U$ by the subgroups $H_c$, used in `infinite_augmentation_exact`, from the passage from generation to exactness in `augmentation_exact_of_generation`.

## Sources

- [`augmentation_exact_of_generation` and `infinite_augmentation_exact`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/GroupTheory/Congruence/ProStability.lean#L163-L196), [augmentation](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Chains.lean#L234-L235) and [infinite coset complex](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/GroupTheory/Congruence/Resolution.lean#L375-L376).
- [Comparator record for `CoboundaryExpanders`](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2487-L2524), 10 October 2026, for the [enclosing theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Main.lean#L88-L112).
