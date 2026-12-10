# Steady states, reproduction number and Lyapunov bound of the age-structured SEQIR model

(Kumar and Abbas 2020, Section 3, with Section 3.2). Let the rates `μ₁, q₁, γ₁, γ₂, γ` be
nonnegative; let the age density `U` and the mixing factors `k₁, k₂` (contact kernel
`k(a, b) = k₁(a) k₂(b)`) be continuous on `ℝ` (only their values at ages `a ≥ 0` enter) and
nonnegative on `[0, ∞)`; let `k₂ U`, the weight `α₃ = lyapunovWeight₃ p U k₂` and the integrand
`k₂ U î₀` of `R₀ = F(0)` (`î₀ = infectiousProfile p k₁ 0`) be integrable on `(0, ∞)`. Then:

1. Steady states (`IsSteadyState`) are exactly the profiles of the force of infection `H k₁`,
   where `H = ∫₀^∞ k₂ U i`: `s = susceptibleProfile k₁ H`, `e = H ê_H`, `q = H q̂_H`, `i = H î_H` on
   `[0, ∞)`, with `H = 0` or `F(H) = 1` (`F = reproductionFunctional p U k₁ k₂`); for `H = 0` they
   are the disease-free state `s = 1`, `e = q = i = 0` (`susceptibleProfile_zero`). The endemic
   ones, with `i ≥ 0` on `[0, ∞)` and not identically zero there, are the profiles of the levels
   `h > 0` with `F(h) = 1`.
2. `R₀ = F(0) = 𝓡₁ + 𝓡₂` (`directReproduction`, `quarantineReproduction`).
3. Along every solution (`IsSolution`) whose fractions lie in `[0, 1]` at ages `a ≥ 0` and times
   `t > 0`, and whose time derivatives of `e, q, i` are bounded by some `M` at ages and times
   `a, t > 0`, the Lyapunov functional `V = lyapunovFunctional p U k₂ e q i` has, at every
   `t > 0`, the derivative `V̇(t) = (∫₀^∞ α₁ s k₁ da - 1) ∫₀^∞ k₂(b) i(b, t) U(b) db`, with
   `α₁ = lyapunovWeight₁ p U k₂`, and `V̇(t) ≤ (R₀ - 1) ∫₀^∞ k₂(b) i(b, t) U(b) db`.
4. For any constant mortality `μ > 0`, `U(a) = μ e^{-μ a}`, and homogeneous mixing `k₁ ≡ 1`,
   `k₂ ≡ κ`, with any real `κ`: `𝓡₁ = κ μ₁ / ((μ + γ)(μ + μ₁ + q₁))`,
   `𝓡₂ = κ γ₁ q₁ / ((μ + γ)(μ + γ₁ + γ₂)(μ + μ₁ + q₁))`, `R₀ = 𝓡₁ + 𝓡₂`, and without quarantine
   (`q₁ = 0`), `R₀ = κ μ₁ / ((μ + γ)(μ + μ₁))`.

The weight in the bound of item 3 is `k₂`, as the source's Eqs. (3.20)–(3.21) give; its
Eqs. (3.22) and (3.30) print `k₁` there.

## Sources

- M. Kumar, S. Abbas, *Analysis of steady state solutions to an age structured SEQIR model with optimal vaccination*, arXiv:2012.10068 (2020), Eqs. (2.3), (3.1)–(3.30) and Section 3.2; Math. Methods Appl. Sci. 45(17) (2022), 10718–10735.
