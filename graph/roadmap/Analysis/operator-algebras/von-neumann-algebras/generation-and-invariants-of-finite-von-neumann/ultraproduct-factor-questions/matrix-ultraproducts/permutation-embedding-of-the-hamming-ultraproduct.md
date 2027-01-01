# Permutation embedding of the Hamming ultraproduct

Fix a nonprincipal ultrafilter $\mathcal U$ on $\mathbb N$. For $n\ge 1$, view each permutation
$\sigma_n\in S_n$ as the matrix $P_{\sigma_n}$ sending $e_j$ to $e_{\sigma_n(j)}$ in the
standard basis of $\mathbb C^n$.

The **permutation embedding** is the injective group homomorphism from the Hamming
ultraproduct to the unitary group of the tracial matrix ultraproduct given by

$$
\iota_{\mathcal U}:\mathbb S^{\mathcal U}\hookrightarrow U(\mathbb M^{\mathcal U}),
\qquad [(\sigma_n)]\longmapsto [(P_{\sigma_n})].
$$

The brackets on the left identify sequences at Hamming distance tending to zero along
$\mathcal U$. On the right, $\mathbb M^{\mathcal U}$ identifies operator-norm-bounded
matrix sequences whose difference tends to zero in normalized Hilbert–Schmidt norm along
$\mathcal U$. The trace on $\mathbb S^{\mathcal U}$ is the restriction along this embedding
of the ultralimit $\tau_{\mathcal U}$ of the normalized matrix traces:

$$
\tau_{\mathcal U}\bigl(\iota_{\mathcal U}([(\sigma_n)])\bigr)
=1-\lim_{n\to\mathcal U}d_n(\sigma_n,\mathrm{id}_n),
$$

where $d_n$ is normalized Hamming distance and $\mathrm{id}_n$ is the identity of $S_n$.

## Depends on

- [Hamming ultraproduct of symmetric groups](hamming-ultraproduct-of-symmetric-groups.md)
- [Normalized Hamming distance](../../../../../../Geometry/geometric-group-theory/finite-permutation-approximations/permutation-stability/normalized-hamming-distance.md)
- [Trace of a square matrix](../../../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)
- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)

## Proof depends on

- [Hamming distance and the Hilbert–Schmidt distance of permutation matrices](hamming-distance-of-permutation-matrices.md)

## Sources

- G. Arzhantseva and L. Păunescu, [Almost commuting permutations are near commuting permutations](https://arxiv.org/abs/1410.2626v2), *Journal of Functional Analysis* (2015), §2 after Definition 2.2 (permutation matrices, the trace formula in terms of distance to the identity, tracial quotient and ultraproduct trace) and the opening of §2.1 (the universal sofic group in that quotient), with matrix sizes $n_k=k$.
- S. Kunnawalkam Elayavalli, [50 Open Problems: Ultraproduct II$_1$ factors](https://arxiv.org/abs/2511.20377v3), v3 (2026-08-25), Problem 6, for the trace convention in the question.
