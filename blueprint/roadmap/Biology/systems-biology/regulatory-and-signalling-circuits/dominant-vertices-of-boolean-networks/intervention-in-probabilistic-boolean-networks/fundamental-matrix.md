# Fundamental Matrix

The fundamental matrix `(I - P + e πᵀ)⁻¹` of a square matrix `P` and a row vector `π`
(row-vector convention): `e πᵀ` is the matrix each of whose rows is `π`, and `⁻¹` is Lean's matrix
inverse, which is `0` when `I - P + e πᵀ` is singular.
