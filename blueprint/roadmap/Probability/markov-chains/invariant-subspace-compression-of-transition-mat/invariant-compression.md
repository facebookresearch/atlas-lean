# Invariant Compression

For a real square matrix `P`, a weight matrix `D` of the same size, and a rectangular
matrix `χ` with the same row indices, the weighted compression is
`(χᵀ * D * χ)⁻¹ * (χᵀ * D * P * χ)`. The square matrix `χᵀ * D * χ` is the weighted Gram
matrix. The nonsingular inverse convention makes the compression zero if this Gram matrix
is singular.
