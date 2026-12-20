# Growth and vertex incidence for coset skeleta

For each prime $p$ and integer $d\ge3$, consider $X_m=X_{p,2d,d,m}$ from the cyclic transvection construction, for $m=0,1,\ldots$. There is a natural number $D$ such that:

- Each $X_m$ has a $d$-face and every face lies in a $d$-face. Its graph of vertices and two-element faces is nonempty and connected.
- The number of vertices tends to infinity as $m\to\infty$.
- For every $m$, at most $D$ distinct $d$-faces contain any given vertex of $X_m$.

## Depends on

- [Prime number](../../../NumberTheory/primes-primality/prime-number.md)
- [Coset complexes from cyclic transvections](cyclic-transvection-coset-complexes.md)
- [Pure weighted simplicial complexes and their face distributions](../local-spectral-high-dimensional-expanders/pure-weighted-complex.md)

## Proof depends on

- [Purity of the coset complex](../local-spectral-high-dimensional-expanders/exists-face-superset-card.md)

## Expansion

Separate the local subgroup size bound and the lower bound for the quotient size from the generation of the quotient by the local subgroups. The relevant steps are `reducedLocalGroup_card_le`, `gquot_card_lower` and the generation input to `finiteCosetComplex_connected`.

## Sources

- [`constructed_pure_bounded_growing` and `constructed_connected_pure_bounded_growing`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Realization.lean#L319-L354).
- [Local subgroup size](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/GroupTheory/Congruence/Basic.lean#L532-L538), [quotient size](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/GroupTheory/Congruence/Basic.lean#L564-L575), [connectivity from generation](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Realization.lean#L156-L174) and [incidence and growth estimates](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Realization.lean#L280-L317).
- [Comparator record for `CoboundaryExpanders`](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2487-L2524), 10 October 2026, for the [enclosing theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Main.lean#L88-L112).
