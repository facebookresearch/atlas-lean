# Determinant after replacing a row by a linear combination

Let $A$ be a square matrix over a commutative ring with identity. Its rows and columns are indexed by a finite set $I$ with decidable equality. Write $A_k$ for row $k$. Given $j\in I$ and scalars $c_k$ for $k\in I$, form $B$ by changing only row $j$, setting it equal to $\sum_{k\in I}c_k A_k$. Then $\det B=c_j\det A$.

## Sources

- Mathlib: [Matrix.det_updateRow_sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L456 "Matrix.det_updateRow_sum").
