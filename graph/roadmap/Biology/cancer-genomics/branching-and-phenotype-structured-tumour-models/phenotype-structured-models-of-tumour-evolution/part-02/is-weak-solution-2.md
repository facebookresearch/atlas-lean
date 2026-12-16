# Global weak solution of the glioma–acidity system

Functions `u_c, u_m, h` of time and
space with spatial gradient witnesses `Du_c, Du_m, Dh` (components `Du t i x`) form a global weak
solution on `[0, ∞) × Ω` of the no-flux problem for
`∂ₜu_c = ∇ · (a_cc ∇(u_c τ_c) + a_cm ∇(u_m τ_m) - J_sum u_c) + f_c`,
`∂ₜu_m = ∇ · (a_mc ∇(u_c τ_c) + a_mm ∇(u_m τ_m) - J_sum u_m) + f_m` and
`∂ₜh = D_h Δh + f_h`, with reaction terms evaluated at `(u_c, u_m, h)` and initial data
`(u_c0, u_m0, h_0)`, when:

1. `(u_c, u_m, h)(t, x)` lies in the closed state set for almost every `(t, x) ∈ (0, ∞) × Ω`;
2. for every `T > 0`, `u_c`, `u_m`, `h` and every component of `Du_c`, `Du_m`, `Dh` lie in
    `L²((0, T) × Ω)`;
3. for almost every `t > 0`, each of `u_c(t)`, `u_m(t)`, `h(t)` lies in `L²(Ω)`, the components of
    its gradient witness at `t` lie in `L²(Ω)`, and the `i`-th component is the weak partial
    derivative `∂ᵢ` of it on `Ω` (`IsWeakPartialDerivOn`);
4. for every `φ ∈ L²(Ω)` whose weak partial derivatives `Dφᵢ` on `Ω` lie in `L²(Ω)` and every
    smooth compactly supported `ψ : ℝ → ℝ`,
    `-∫_{(0,∞)} ψ'(t) (∫_Ω u_c(t) φ) dt - ψ(0) ∫_Ω u_c0 φ =
    ∫_{(0,∞)} ψ(t) (-∫_Ω ∑ᵢ F_c(t)ᵢ Dφᵢ + ∫_Ω f_c(u_c, u_m, h)(t) φ) dt`, where `F_c(t)ᵢ` is
    `fluxC` at the values, the `i`-th gradient components and `J_sum(t)ᵢ`; the same holds for
    `u_m` with `fluxM`, `f_m`, `u_m0`, and for `h` with flux `D_h Dh(t)ᵢ`, `f_h`, `h_0`.

Integrals are Lebesgue integrals, taken to be `0` when the integrand is not integrable.

## Sources

- P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under acidosis*, arXiv:2106.15241 (2021), Theorem 4.3: regularity (4.13) and weak equations (4.14a)–(4.14c) for system (3.51a)–(3.51c), (3.11), with the time derivative tested against `ψ` and the initial data entering through `ψ(0)`.
