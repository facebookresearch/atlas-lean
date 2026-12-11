# Observed mass split into retained counts and total dropout

For `φ > 0` and `μ ≥ 0`,
`P(Y = y) = (1 - σ(γ₀ + γ₁ y)) f_NB(y; μ, φ) + [y = 0] ∑_x σ(γ₀ + γ₁ x) f_NB(x; μ, φ)`: a retained
count `y`, plus, at `y = 0`, every dropout, the count `x = 0` included.
