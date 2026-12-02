# Invariant of motion and peak of the behavioral-feedback SIR model

Let `γ > 0`,
`a ≥ 0`, and let `b : ℝ → ℝ` be positive, differentiable and non-decreasing on `[0, 1]`; write
`f(x) = x b(x)`, `R = reproductionNumber b a γ`, `ρ = rho b a γ`,
`g = integratingExponent b a γ`, `ψ = invariant b a γ`, `y_a = peakBound b a γ`,
`f⁻¹(γ (1 + a y)) = susceptibleAtThreshold b a γ y` and `φ = peakMap b a γ`. Then:

* `f` is strictly increasing on `[0, 1]`, and
  `(b(x) / (1 + a y)) x y - γ y = (R(x, y) - 1) γ y` for `y ≥ 0`.
* **Basic dynamics.** Every state `(x₀, y₀, z₀)` of the simplex has a solution
  (`IsSolution b a γ`) on `[0, ∞)`, and for every solution starting in the simplex: every
  solution with the same initial state agrees with it on `[0, ∞)`; it stays in the simplex;
  `x` is non-increasing; `y(t) > 0` for all `t ≥ 0` if and only if `y(0) > 0`; `x(t) → x∞`,
  `y(t) → 0` and `z(t) → 1 - x∞` for some `x∞`; if `y(0) > 0` and `R(x(0), y(0)) ≤ 1`, `y` is
  strictly decreasing on `[0, ∞)`; if `y(0) > 0` and `R(x(0), y(0)) > 1`, there is a peak time
  `t̂ > 0` with `y` strictly increasing on `[0, t̂]` and strictly decreasing on `[t̂, ∞)`; and if
  `y(0) = 0`, then `y(t) = 0` for all `t ≥ 0`.
* **Invariant of motion.** `ψ` is differentiable at every `(x, y)` with `0 < x < 1`, with
  derivative `(h, k) ↦ e^{-g(x)} ρ(x, y) h + e^{-g(x)} k`, so `ψ_x = e^{-g(x)} ρ(x, y)` and
  `ψ_y = e^{-g(x)}`; and `ψ(x(t), y(t)) = ψ(x(0), y(0))` for all `t ≥ 0` along every solution
  starting in the simplex with `x(0) > 0`.
* **Peak.** For every solution starting in the simplex with `y(0) > 0`: if `R(x(0), y(0)) ≤ 1`,
  then `y(t) ≤ y(0)` for all `t ≥ 0`. If `R(x(0), y(0)) > 1`, then for every `y ∈ (0, y_a]`
  there is exactly one `x ∈ [0, 1]` with `x b(x) = γ (1 + a y)`; `φ` is strictly increasing on
  `(0, y_a]`, with derivative `φ'(y) = e^{-g(f⁻¹(γ (1 + a y)))}` at every `y ∈ (0, y_a)`; and
  there is a time `t̂ > 0` with `y(t) ≤ y(t̂)` for all `t ≥ 0`, `y(t̂) ∈ (0, y_a]`,
  `φ(y(t̂)) = ψ(x(0), y(0))`, so `y(t̂) = φ⁻¹(ψ(x(0), y(0)))`
  (`Function.invFunOn φ (Ioc 0 y_a)`), and `x(t̂) b(x(t̂)) = γ (1 + a y(t̂))`.
* **Control.** Let `ȳ ∈ (0, 1)` with `R(1 - ȳ, ȳ) > 1` and `x̄ = f⁻¹(γ (1 + a ȳ))`. Then
  `x̄ ∈ (0, 1 - ȳ)`, `R(x̄, ȳ) = 1` and `φ(ȳ) = ψ(x̄, ȳ)`; for `x ≥ 0`, `y > 0`, `x + y ≤ 1`
  and `R(x, y) > 1`, `ψ(x, y) ≤ ψ(x̄, ȳ)` if and only if `φ⁻¹(ψ(x, y)) ≤ ȳ`. Every solution
  starting in the simplex at a state of `D⁻_ȳ` (`safeRegion b a γ ybar`) stays in `D⁻_ȳ` with
  `y ≤ ȳ`. Every solution starting in the simplex at a state of `D⁺_ȳ`
  (`unsafeRegion b a γ ybar`) exceeds `ȳ` at some time, and it first reaches `y = ȳ` at a time
  `t*` with `x(t*) = h(x(0), y(0))` (`susceptibleAtCapacity b a γ ybar`), where
  `h(x(0), y(0)) ∈ (x̄, 1 - ȳ]`. For the feedback policy `μ = capacityFeedback b a γ ybar`,
  which is `ρ(x, ȳ)` on `y = ȳ` for `x > x̄` and `0` elsewhere: from every state of `D_ȳ`
  (`capacityRegion ybar`) there is a closed-loop solution (`IsControlledSolution` with the
  control `u(t) = μ(x(t), y(t))`); and every closed-loop solution starting in `D_ȳ` stays in
  `D_ȳ`, with `u(t) ∈ [0, 1]` for all `t ≥ 0`. Starting in `D⁻_ȳ`, it has `u(t) = 0` for all
  `t ≥ 0`, so its cost `∫₀^∞ u` is `0`. Starting in `D⁺_ȳ`, it has times `t₁ < t₂` with
  `u = 0` on `[0, t₁)`, `y = ȳ` on `[t₁, t₂]`, `x(t₁) = h(x(0), y(0))`, `x(t₂) = x̄`,
  `u(t) = ρ(x(t), ȳ)` on `[t₁, t₂)` and `u = 0` on `[t₂, ∞)`; `u` is integrable on `[0, ∞)`
  and `∫₀^∞ u = (1 / (γ ȳ)) ∫_{x̄}^{h(x(0), y(0))} ρ(x, ȳ) dx`.

## Sources

- M. Alutto, L. Cianfanelli, G. Como, F. Fagnani, F. Parise, *Behavioral-feedback SIR epidemic model: analysis and control*, 2025 IEEE 64th Conference on Decision and Control (CDC), 3615–3621, Sections 2–4.
