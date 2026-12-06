# Normal form of an orthogonal matrix

For every `A ∈ O(n)` there are `P ∈ O(n)`, block sizes
`d : Fin k → ℕ` with `∑ i, d i = n`, a monotone family of angles `θ i ∈ [0, π]` (with
`θ i ∈ {0, π}` when `d i = 1` and `0 < θ i < π` when `d i = 2`) and matrices `R i` with
`Matrix.IsRotationBlockMatrix (θ i) (R i)` such that `Pᵀ * A * P` is the block-diagonal matrix with
blocks `R 0, R 1, …` placed consecutively along the diagonal: it is
`Matrix.blockDiagonal' R` reindexed along `finSigmaFinEquiv : (Σ i, Fin (d i)) ≃ Fin (∑ i, d i)`
followed by `finCongr`.
