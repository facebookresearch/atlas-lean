# Weak solution with a dual time derivative and an `L²` initial trace

Functions
`u_c, u_m, h` with gradient witnesses `Du_c, Du_m, Dh` form a global weak solution of the no-flux
problem (`IsWeakSolution`), and each component `u` (`u_c`, `u_m` or `h`, with initial datum `u₀`
equal to `u_c0`, `u_m0` or `h_0`) also satisfies:

1. for every `T > 0` there is `c ∈ L²(0, T)` with
    `|∫_{(0,T)} ψ'(t) (∫_Ω u(t) φ) dt| ≤ ∫_{(0,T)} |ψ(t)| c(t) ‖φ‖_{H¹} dt` for every smooth
    `ψ : ℝ → ℝ` whose support is compact and contained in `(0, T)` and every `φ ∈ L²(Ω)` whose weak
    partial derivatives `Dφᵢ` on `Ω` lie in `L²(Ω)`, where
    `‖φ‖_{H¹} = (∫_Ω φ² + ∑ᵢ ∫_Ω Dφᵢ²)^{1/2}` (that is, `∂ₜu ∈ L²(0, T; H¹(Ω)′)`);
2. `∫_Ω (u(t) - u₀)² → 0` as `t → 0⁺` outside a null set of times (the initial datum is taken in
    `L²(Ω)`).

Integrals are Lebesgue integrals, taken to be `0` when the integrand is not integrable.

## Sources

- P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under acidosis*, arXiv:2106.15241 (2021), Theorem 4.3: regularity (4.13) and weak equations (4.14a)–(4.14c), with the initial data taken in `L²(Ω)`.
