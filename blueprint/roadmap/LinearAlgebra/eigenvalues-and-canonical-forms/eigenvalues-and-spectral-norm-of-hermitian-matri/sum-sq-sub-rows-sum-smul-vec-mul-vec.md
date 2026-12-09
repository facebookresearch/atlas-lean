# Row distances along an orthonormal basis

For an orthonormal basis `(ψ_k)` of
`EuclideanSpace ℝ ι`, a finite set `s` of indices and coefficients `c_k`, the rows of
`M = ∑_{k ∈ s} c_k ψ_k ψ_kᵀ` satisfy

`∑_z (M x z - M y z)² = ∑_{k ∈ s} (c_k (ψ_k(x) - ψ_k(y)))²`:

the Euclidean distance between rows `x` and `y` of `M` is the Euclidean distance between the
points `(c_k ψ_k(x))_{k ∈ s}` and `(c_k ψ_k(y))_{k ∈ s}`.
