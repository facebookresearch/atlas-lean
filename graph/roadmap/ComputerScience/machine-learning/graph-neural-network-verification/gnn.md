# GNN

An `n`-GNN whose activations are named by elements of `α`: `L ≥ 1` layers, dimensions
`dim 0 = n` and `dim ℓ > 0` (so `n ≥ 1`), and for each layer an activation name and rational
matrices `C`, `Aout`, `Ain`, `R` of size `d_ℓ × d_{ℓ-1}` and a bias `b ∈ ℚ^{d_ℓ}`. With `α` a
fixed family of names, this is the data of a GNN given as an input to an algorithm.
