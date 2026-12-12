# Weak time derivative with a terminal value

`HasWeakTimeDerivTerminal Ω T f g f_T` holds
if `f, g ∈ L²(Q)` with `Q = Ω × (0, T)`, `f_T ∈ L²(Ω)`, and for every space-time test function `ψ`
supported in `ℝⁿ × (0, ∞)`,
`∫_Q f(z) Dψ(z)(0, 1) dz + ∫_Q g(z) ψ(z) dz = ∫_Ω f_T(x) ψ(x, T) dx`.

## Sources

- P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 5, (5.8) (terminal conditions of the adjoint system) and Theorem 5.2 (adjoint states in `H¹(0, T; H)`).
