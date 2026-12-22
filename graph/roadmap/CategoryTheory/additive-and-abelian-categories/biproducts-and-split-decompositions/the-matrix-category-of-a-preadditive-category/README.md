# The matrix category of a preadditive category

For a type of objects $C$, a matrix-category object consists of a finite indexing type $I$ in Lean’s lowest type universe (`Type 0`) and a family $(X_i)_{i\in I}$ of elements of $C$. When $C$ is a preadditive category, an arrow to $(Y_j)_{j\in J}$ is a matrix with entries $f_{ij}:X_i\to Y_j$. The identity has identities on the diagonal and zeros elsewhere; for a second matrix $g$ from $(Y_j)_{j\in J}$ to $(Z_k)_{k\in K}$ the composite has entries $\sum_j g_{jk}\circ f_{ij}$.

## Idea

The indices record formal summands, so the empty family is allowed. Passing through a middle family accounts for the sum over its indices in matrix multiplication.

## Statements

- [The matrix category of a preadditive category: definition](statement.md) — `CategoryTheory.Mat_`.
