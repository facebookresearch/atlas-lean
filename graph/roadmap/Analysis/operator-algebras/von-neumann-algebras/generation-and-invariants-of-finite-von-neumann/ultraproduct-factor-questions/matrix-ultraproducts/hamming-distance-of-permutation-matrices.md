# Hamming distance and the Hilbert–Schmidt distance of permutation matrices

Let $n\ge 1$ be an integer and let $S_n$ be the symmetric group on $\{1,\ldots,n\}$.
For $\sigma\in S_n$, let $P_\sigma\in M_n(\mathbb C)$ send the
$j$-th standard basis vector $e_j$ to $e_{\sigma(j)}$. Use the normalized Hilbert–Schmidt
norm $\|A\|_{2,n}=(\operatorname{Tr}(A^*A)/n)^{1/2}$, where $A^*$ is the conjugate
transpose and $\operatorname{Tr}$ is the sum of the diagonal entries.

For all $\sigma,\rho\in S_n$, the normalized Hamming distance satisfies

$$
\frac{1}{n}\bigl|\{1\le j\le n:\sigma(j)\ne\rho(j)\}\bigr|
=\frac{1}{2}\|P_\sigma-P_\rho\|_{2,n}^2.
$$

## Depends on

- [Symmetric group](../../../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [Normalized Hamming distance](../../../../../../Geometry/geometric-group-theory/finite-permutation-approximations/permutation-stability/normalized-hamming-distance.md)
- [Trace of a square matrix](../../../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)

## Proof depends on

None.

## Sources

- G. Arzhantseva and L. Păunescu, [Almost commuting permutations are near commuting permutations](https://arxiv.org/abs/1410.2626v2), *Journal of Functional Analysis* (2015), §1, footnote 1, and §2, Definition 2.1 and the norm convention after Definition 2.2.
- For the action on column vectors: the mathlib Community, *mathlib4*, [`Matrix.permMatrix_mulVec` and `Matrix.permMatrixHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Permutation.lean#L72-L92).
