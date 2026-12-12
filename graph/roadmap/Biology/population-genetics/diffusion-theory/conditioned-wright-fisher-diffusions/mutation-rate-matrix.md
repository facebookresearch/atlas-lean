# Conditioned Wright–Fisher diffusions

The mutation rate matrix `γ = ½ θ (P - 1)` of an overall mutation rate `θ` and a matrix `P`,
`γᵢⱼ = ½ θ (Pᵢⱼ - δᵢⱼ)` (Burden and Griffiths 2023, Eq. (27), numbered as in arXiv:2107.13197v3).
It is meant for `θ ≥ 0` and a stochastic matrix `P` (`Matrix.rowStochastic`); the definition
accepts any real `θ` and any square matrix `P`.
