# Conjugate transpose of a matrix

For row and column index types $M,N$ and entries in a type with star,
the conjugate transpose of $A:M\times N\to R$ is the matrix on
$N\times M$ obtained by transposing and applying star to each entry:
$(A^*)_{ji}=\operatorname{star}(A_{ij})$.

## Sources

- The mathlib Community, [Matrix.conjTranspose](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/ConjTranspose.lean#L31-L46).
