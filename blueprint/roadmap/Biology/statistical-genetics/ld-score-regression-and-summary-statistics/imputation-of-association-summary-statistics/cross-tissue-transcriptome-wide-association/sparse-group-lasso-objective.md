# Sparse Group Lasso Objective

Sparse group-lasso criterion: the least-squares loss plus `lam₁ * ∑ i, ‖B·i‖₁ / N i`
(an ℓ₁ penalty on each tissue's effect column, divided by its sample count) plus
`lam₂ * ∑ j, ‖Bj·‖₂` (a Euclidean penalty on each SNP's effects across the tissues).
