# Hamming ultraproduct of symmetric groups

Fix a nonprincipal ultrafilter $\mathcal U$ on $\mathbb N$ and use positive indices $n$.
Write $S_n$ for the group of permutations of $\{1,\ldots,n\}$ with normalized Hamming distance

$$
d_n(\sigma,\rho)=\frac{1}{n}\bigl|\{j:\sigma(j)\ne\rho(j)\}\bigr|.
$$

The **Hamming ultraproduct** $\mathbb S^{\mathcal U}$ is the metric group of sequences
$\sigma=(\sigma_n)_{n\ge 1}$, with $\sigma_n\in S_n$, modulo the relation

$$
\sigma\sim\rho \quad\Longleftrightarrow\quad
\lim_{n\to\mathcal U}d_n(\sigma_n,\rho_n)=0.
$$

Multiplication and inversion act coordinatewise on representatives. The distance between
$[\sigma]$ and $[\rho]$ is $\lim_{n\to\mathcal U}d_n(\sigma_n,\rho_n)$.

## Depends on

- [Symmetric group](../../../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [Normalized Hamming distance](../../../../../../Geometry/geometric-group-theory/finite-permutation-approximations/permutation-stability/normalized-hamming-distance.md)

## Proof depends on

None.

## Sources

- V. G. Pestov and A. Kwiatkowska, [An introduction to hyperlinear and sofic groups](https://arxiv.org/abs/0911.4266v4), *Appalachian Set Theory 2006–2012* (2012), §3.2, the quotient and its metric following (3.1), Example 3.3 and Definition 5.1. Here the group at index $n$ is $S_n$.
- S. Kunnawalkam Elayavalli, [50 Open Problems: Ultraproduct II$_1$ factors](https://arxiv.org/abs/2511.20377v3), v3 (2026-08-25), opening conventions and Problem 6. The product index and the group subscript are both written $n$ here.
