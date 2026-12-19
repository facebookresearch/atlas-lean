# Weak time derivative with an initial value

`HasWeakTimeDerivInitial Ω T f g f₀` holds if
`f, g ∈ L²(Q)` with `Q = Ω × (0, T)`, `f₀ ∈ L²(Ω)`, and for every space-time test function `ψ`
supported in `ℝⁿ × (-∞, T)`,
`∫_Q f(z) Dψ(z)(0, 1) dz + ∫_Q g(z) ψ(z) dz = -∫_Ω f₀(x) ψ(x, 0) dx`.

## Sources

- P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, (1.6) (initial conditions), (2.2) (the factor `H¹(0, T; H)` of `Z`) and Definition 2.1, (2.11).
