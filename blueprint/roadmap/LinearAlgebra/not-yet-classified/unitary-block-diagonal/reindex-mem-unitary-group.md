# Unitarity under index equivalences

Let R be a semiring with an additive, multiplicative star operation, and let m,n be finite
index types with decidable equality. For A : Matrix m m R and equivalences e₁,e₂ : n≃m,

A.submatrix e₁ e₂ ∈ unitary(Matrix n n R) ↔ A ∈ unitary(Matrix m m R).

The entry of A.submatrix e₁ e₂ at (i,j) is A(e₁ i,e₂ j). In particular, reindexing a unitary
matrix along the inverse of an index equivalence preserves unitarity. The row and column
equivalences may differ; no commutativity or nonempty-index assumption is required.
