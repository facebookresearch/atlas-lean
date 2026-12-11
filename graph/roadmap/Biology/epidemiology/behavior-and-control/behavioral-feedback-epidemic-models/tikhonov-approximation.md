# Tikhonov approximation of the adaptive-contact-rate SIR model on a finite window

Let
`c, α, u > 0`, let `γ` be any real number, let `g : ℝ → ℝ` be `C¹` and strictly increasing on `ℝ`,
and let `h : ℝ → ℝ` be `C¹` and strictly decreasing on `[0, ∞)`. Let `T > 0` and let `S̄` solve
the reduced slow equation `S̄' = -c β_e S̄ I_e` on `[0, T]` (derivatives within `[0, T]`), where
at `cs = c S̄`, `β_e = γ / cs` and `I_e = h⁻¹(g(γ / cs)) / u` (`endemicInfected`), and suppose
that for every `τ ∈ [0, T]`: `S̄(τ) > 0`, (A4) holds at `cs = c S̄(τ)` (`g(γ / cs)` lies in the
interior of `h '' [0, ∞)`), `g'(γ / cs) > 0` and `h'(u I_e) < 0`. Then for every `I₀ > 0` and
every `β₀` there are `ε₀ > 0`, `C` and `κ > 0` such that for every `ε ∈ (0, ε₀)` the full model
in slow time (`IsFullSolution`: `S̃' = -c β S̃ I`, `ε I' = (c S̃ β - γ) I`,
`ε β' = -α (g(β) - h(u I))`) has a solution on `[0, T]` with initial state `(S̄(0), I₀, β₀)`, and
every such solution satisfies, for every `τ ∈ [0, T]`, `|S̃(τ) - S̄(τ)| ≤ C ε` and
`dist ((I(τ), β(τ)), (I_e, β_e)) ≤ C (e^{-κ τ / ε} + ε)` (maximum distance), with `(I_e, β_e)`
taken at `cs = c S̄(τ)`. This bounds only the distance from the quasi-steady state, and `ε₀`, `C`
and `κ` depend on `(I₀, β₀)`; it does not compare `(I, β)` with a solution of the reduced model
during the initial layer.

## Sources

- Al-Radhawi, Sadeghi and Sontag, arXiv:2103.08488v2, Section III.C: a weaker form of Proposition 2, for the slow-time model (8) and the reduced slow equation (9), which the source derives from Khalil, Nonlinear Systems, 3rd ed., Theorem 11.1, and its Theorem 1. Proposition 2 states, with one `ε*` for all initial values `(I₀, β₀)`, that `S̃ - S̄ = O(ε)` and that `I` and `β` are within `O(ε)` of the solution of the reduced model (6) taken at the fast time `τ / ε`, uniformly on `[0, T]`, the initial layer included; this theorem does not state that comparison or that uniformity. The derivative conditions are not stated in the source, and the existence of solutions is standard; not stated in the cited source.
