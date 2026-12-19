# Vandermonde determinant

Let $R$ be a commutative ring with identity, $n\ge0$ an integer and $v_1,\ldots,v_n\in R$, not necessarily distinct. The matrix $W$ with entries $W_{ij}=v_i^{j-1}$ for $1\le i,j\le n$ satisfies

$$
\det W=\prod_{1\le i<j\le n}(v_j-v_i).
$$

Zeroth powers and empty products are one, including the determinant of the empty matrix.

## Sources

- Mathlib: [Matrix.det_vandermonde](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Vandermonde.lean#L220 "Matrix.det_vandermonde").
