# Convergence against test functions on `(0, T) × Ω`

A sequence `uⱼ(t, x)` converges to
`w(t, x)` when `∫_Q uⱼ ψ → ∫_Q w ψ` for every test function `ψ` on `Q = (0, T) × Ω`
(`CylinderSobolev.IsCylinderTestFunction T Ω`), the integrals taken for the product Lebesgue
measure.

## Sources

- H. Garcke and K. F. Lam, arXiv:1608.08758v2, Section 6 (the weak formulation is tested against `δ ∈ C_c^∞(0, T)` to pass to the limits of Theorems 2.3 and 2.4).
