# Determinant of an upper block-triangular matrix

For a commutative ring $R$, finite index types $I,J$ with decidable equality, and matrices $A\in\operatorname{Mat}_{I\times I}(R)$, $B\in\operatorname{Mat}_{I\times J}(R)$, $D\in\operatorname{Mat}_{J\times J}(R)$, one has $\det\begin{pmatrix}A&B\\0&D\end{pmatrix}=\det(A)\det(D)$.

## Sources

- Mathlib 4.36.0, pinned source — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L702), Matrix.det_fromBlocks_zero₂₁; actual declaration and surrounding context read.
