# Bounded-degree coboundary expanders over F₂ in dimensions at least three

For every integer $d\ge3$ there are a natural number $D$, a real number $\epsilon>0$ and a sequence $(X_m)_{m\ge0}$ of finite simplicial complexes with the following properties.

Each $X_m$ is a family of subsets of a finite set of labelled vertices, closed under taking subsets and containing the empty face and every singleton. Its graph of vertices and two-element faces is nonempty and connected. Writing $X_m(i)$ for the faces with $i+1$ vertices, $X_m(d)$ is nonempty and each face is contained in a member of $X_m(d)$. Every vertex belongs to at most $D$ such members, and $|X_m(0)|\to\infty$ as $m\to\infty$.

On $X=X_m$ an $i$-cochain is a map $f:X(i)\to\mathbb F_2$. Its norm is

$$
\|f\|_i=\sum_{\substack{\sigma\in X(i)\\f(\sigma)\ne0}}
\frac{|\{\tau\in X(d):\sigma\subseteq\tau\}|}{\binom{d+1}{i+1}|X(d)|}.
$$

The coboundary $\delta_i f$ sums $f$ modulo two over the $i$-faces of each $(i+1)$-face. Take $B^0$ to consist of constant cochains and $B^{i+1}=\operatorname{im}\delta_i$. For every $m$, every integer $0\le i<d$ and every $i$-cochain $f$ on $X_m$,

$$
\epsilon\min_{b\in B^i}\|f-b\|_i\le\|\delta_i f\|_{i+1}.
$$

## Depends on

- [Finite abstract simplicial complex](../rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Pure weighted simplicial complexes and their face distributions](../local-spectral-high-dimensional-expanders/pure-weighted-complex.md)
- [Cochains and the coboundary operator over F₂](../coboundary-and-cosystolic-expansion/cochains-coboundary.md)
- [Coboundary expansion of a simplicial complex](../coboundary-and-cosystolic-expansion/coboundary-expansion.md)

## Proof depends on

- [Growth and vertex incidence for coset skeleta](growth-and-incidence-of-coset-skeleta.md)
- [Three sufficient conditions for expansion of the coset skeleta](../coboundary-and-cosystolic-expansion/expansion-of-coset-skeleta-from-three-inputs.md)
- [Uniform control of distance to cocycles on coset skeleta](../coboundary-and-cosystolic-expansion/uniform-distance-to-cocycles-for-coset-skeleta.md)
- [Exactness of the infinite coset complex in degree zero](../coboundary-and-cosystolic-expansion/augmentation-exactness-of-the-unreduced-coset-complex.md)
- [Exactness of the infinite coset complex in positive degrees](../coboundary-and-cosystolic-expansion/exactness-of-the-unreduced-coset-complex.md)
- [Uniform homology vanishing for polynomial congruence subgroups](../coboundary-and-cosystolic-expansion/uniform-vanishing-for-polynomial-congruence-subgroups.md)
- [Infinitely many primes](../../../NumberTheory/distribution-of-primes/prime-gaps-short-intervals/bonse-s-inequality/bonse-primes-infinite.md)

## Sources

- [Face conventions and `MainStatement`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Complex.lean#L19-L95), [attainment of the minimum](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Complex.lean#L202-L211) and [`proZero_of_target_vanishing` and `main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Main.lean#L73-L112).
- [Augmentation and reduction to positive degrees](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/GroupTheory/Congruence/ProStability.lean#L193-L221) and [assembly with the same family](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Realization.lean#L717-L731).
- [Named statement and permitted axioms](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CoboundaryExpanders.json), [comparison target](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CoboundaryExpanders.lean#L80-L92) and [scope](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/docs/177.md).
- [Comparator record for `CoboundaryExpanders`](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2487-L2524), 10 October 2026, for the [enclosing theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Main.lean#L88-L112).
