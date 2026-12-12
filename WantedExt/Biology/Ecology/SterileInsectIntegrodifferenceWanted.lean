/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.SterileInsectIntegrodifference
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Necessary conditions for the optimal sterile-insect release ratio

The page's two theorems for the integrodifference model of
`Domains.Biology.Ecology.SterileInsectIntegrodifference`: the control-to-state map is
differentiable, with a sensitivity solving the linearized equation, and an optimal release
ratio admits an adjoint state and satisfies the variational inequality of the stationarity
condition, which at an interior value is the cubic `X³ + b X² + d = 0` in `X = 1 + B r`.

Two clauses depart from the source's displays, as the page records: the linearization and the
adjoint carry the derivative of the mating fraction in the wild density
(`hasDerivAt_matingFraction_mul_ricker`), which the source's (11) and (15) drop, and the
cubic's constant term carries the factor `B²`. The source does not prove the corrected forms.

## References

* K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, "Optimal control for disease vector
  management in SIT models: an integrodifference equation approach", *Journal of Mathematical
  Biology* 78 (2019), 1821–1839, <https://doi.org/10.1007/s00285-019-01327-6>, Theorem 1 (the
  adjoint (11) and the characterization (12)–(13)) and Theorem 2 (the sensitivity
  (15)–(17)).
-/

open Filter MeasureTheory Real Set
open scoped Topology

open Domains.Biology.Ecology.SterileInsectIntegrodifference

@[expose] public section

namespace WantedExt.Biology.Ecology.SterileInsectIntegrodifferenceWanted

variable {X : Type*} [MeasurableSpace X]

/-- **The control-to-state map is differentiable.** On a measurable habitat of finite measure,
with a nonnegative jointly measurable kernel whose rows are integrable with integral at most
`1`, measurable bounded data `W₀ > 0`, `W̄ > 0` and `K`, and a state positive on the habitat:
for an admissible ratio and an admissible variation, the difference quotients of the states
converge pointwise to a sensitivity `ψ`,
which solves the linearization of the state equation with `ψ₀ = 0`. The coefficient of the
linearization is the derivative in `W` of the whole integrand, so it carries the
mating-fraction term of `hasDerivAt_matingFraction_mul_ricker`; the source's (15) keeps only
`∂_W f` times the mating fraction, and does not prove the corrected form.

Source: K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, "Optimal control for disease
vector management in SIT models: an integrodifference equation approach", *Journal of
Mathematical Biology* 78 (2019), 1821–1839, https://doi.org/10.1007/s00285-019-01327-6,
Theorem 2 and its equations (15)–(17). -/
theorem_wanted exists_sensitivity {μ : Measure X} {Ω : Set X} {k : X → X → ℝ} {A : ℝ}
    {K Wbar W₀ : X → ℝ} {T : ℕ} {rmax : ℝ} {r l W : ℕ → X → ℝ}
    (hΩ : MeasurableSet Ω) (hk : ∀ x y, 0 ≤ k x y) (hkmeas : Measurable (Function.uncurry k))
    (hkint : ∀ x ∈ Ω, IntegrableOn (k x) Ω μ ∧ (∫ y in Ω, k x y ∂μ) ≤ 1)
    (hμ : IsFiniteMeasure (μ.restrict Ω))
    (hW₀ : Measurable W₀ ∧ (∀ x ∈ Ω, 0 < W₀ x) ∧ ∃ c : ℝ, ∀ x ∈ Ω, W₀ x ≤ c)
    (hWbar : Measurable Wbar ∧ (∀ x ∈ Ω, 0 < Wbar x) ∧ ∃ c : ℝ, ∀ x ∈ Ω, Wbar x ≤ c)
    (hK : Measurable K ∧ ∃ c : ℝ, ∀ x ∈ Ω, |K x| ≤ c)
    (hWpos : ∀ t, ∀ x ∈ Ω, 0 < W t x) (hA : 0 < A)
    (hr : IsAdmissibleControl Ω T rmax r) (hl : ∀ t, Measurable (l t))
    (hW : IsStateSolution μ Ω k A K Wbar W₀ T r W) :
    ∃ ψ : ℕ → X → ℝ,
      (∀ x ∈ Ω, ψ 0 x = 0) ∧
      (∀ t < T, ∀ x ∈ Ω, ψ (t + 1) x =
        (∫ y in Ω, k x y *
            (W t y * (A * exp (-(K y * W t y)) * (1 - K y * W t y)) /
                (W t y + r t y * Wbar y) +
              ricker A K (W t y) y * (r t y * Wbar y) / (W t y + r t y * Wbar y) ^ 2) *
            ψ t y ∂μ) -
          ∫ y in Ω, (matingFraction (r t y) (W t y) (Wbar y)) ^ 2 * l t y *
            (Wbar y / W t y) * k x y * ricker A K (W t y) y ∂μ) ∧
      ∀ ε : ℕ → ℝ, ∀ V : ℕ → ℕ → X → ℝ, (∀ j, ε j ≠ 0) → Tendsto ε atTop (𝓝 0) →
        (∀ j, IsAdmissibleControl Ω T rmax (fun t x => r t x + ε j * l t x)) →
        (∀ j, IsStateSolution μ Ω k A K Wbar W₀ T (fun t x => r t x + ε j * l t x) (V j)) →
        ∀ t ≤ T, ∀ x ∈ Ω,
          Tendsto (fun j => (V j t x - W t x) / ε j) atTop (𝓝 (ψ t x))

/-- **The necessary conditions for an optimal release ratio.** On a measurable habitat of
finite measure, with a nonnegative jointly measurable kernel whose rows are integrable with
integral at most `1`, measurable bounded data `W₀ > 0`, `W̄ > 0` and `K`, a state positive on
the habitat, nonnegative costs `m`, `n`, a positive quadratic weight `s` and `r_max > 0`:
an optimal ratio admits an adjoint state with the transversality condition `λ_T = 0`, and
almost everywhere on the habitat it satisfies the variational inequality of the stationarity
condition `S`: it is `0` with `S(0) ≥ 0`, or interior with `S(r) = 0`, or `r_max` with
`S(r_max) ≤ 0`. Where the
coefficient `A₁` is positive, the interior case is the source's cubic: `X = 1 + B r` is a
positive root of `X³ + b X² + d = 0`, which is unique because `d < 0` there (Descartes'
rule); `strictMonoOn_stationarity` gives the uniqueness of the stationary ratio itself.

Source: K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, "Optimal control for disease
vector management in SIT models: an integrodifference equation approach", *Journal of
Mathematical Biology* 78 (2019), 1821–1839, https://doi.org/10.1007/s00285-019-01327-6,
Theorem 1, equations (11)–(13). The source truncates the characterization at zero only and
drops the mating-fraction term of the adjoint and the factor `B²` of `d`; it does not prove
the corrected forms, which the page gives. -/
theorem_wanted exists_adjoint_of_isOptimalControl {μ : Measure X} {Ω : Set X} {k : X → X → ℝ}
    {A : ℝ} {K Wbar W₀ : X → ℝ} {T : ℕ} {rmax : ℝ} {m n s : ℕ → ℝ} {r W : ℕ → X → ℝ}
    (hΩ : MeasurableSet Ω) (hk : ∀ x y, 0 ≤ k x y) (hkmeas : Measurable (Function.uncurry k))
    (hkint : ∀ x ∈ Ω, IntegrableOn (k x) Ω μ ∧ (∫ y in Ω, k x y ∂μ) ≤ 1)
    (hμ : IsFiniteMeasure (μ.restrict Ω))
    (hW₀ : Measurable W₀ ∧ (∀ x ∈ Ω, 0 < W₀ x) ∧ ∃ c : ℝ, ∀ x ∈ Ω, W₀ x ≤ c)
    (hWbar : Measurable Wbar ∧ (∀ x ∈ Ω, 0 < Wbar x) ∧ ∃ c : ℝ, ∀ x ∈ Ω, Wbar x ≤ c)
    (hK : Measurable K ∧ ∃ c : ℝ, ∀ x ∈ Ω, |K x| ≤ c)
    (hWpos : ∀ t, ∀ x ∈ Ω, 0 < W t x) (hA : 0 < A)
    (hm : ∀ t, 0 ≤ m t) (hn : ∀ t, 0 ≤ n t) (hs : ∀ t, 0 < s t) (hrmax : 0 < rmax)
    (hopt : IsOptimalControl μ Ω k A K Wbar W₀ T rmax m n s r W) :
    ∃ lam : ℕ → X → ℝ, IsAdjointSolution μ Ω k A K Wbar T m r W lam ∧
      ∀ t < T, ∀ᵐ x ∂μ.restrict Ω,
        ((r t x = 0 ∧
            0 ≤ stationarity (coeffA μ Ω k A K lam W t x) (coeffB Wbar W t x)
              (coeffC n Wbar t x) (coeffD s Wbar t x) 0) ∨
          (0 < r t x ∧ r t x < rmax ∧
            stationarity (coeffA μ Ω k A K lam W t x) (coeffB Wbar W t x)
              (coeffC n Wbar t x) (coeffD s Wbar t x) (r t x) = 0) ∨
          (r t x = rmax ∧
            stationarity (coeffA μ Ω k A K lam W t x) (coeffB Wbar W t x)
              (coeffC n Wbar t x) (coeffD s Wbar t x) rmax ≤ 0)) ∧
        (0 < coeffA μ Ω k A K lam W t x → 0 < r t x → r t x < rmax →
          0 < 1 + coeffB Wbar W t x * r t x ∧
            (1 + coeffB Wbar W t x * r t x) ^ 3 +
                cubicCoeffB (coeffB Wbar W t x) (coeffC n Wbar t x) (coeffD s Wbar t x) *
                  (1 + coeffB Wbar W t x * r t x) ^ 2 +
                cubicCoeffD (coeffA μ Ω k A K lam W t x) (coeffB Wbar W t x)
                  (coeffD s Wbar t x) = 0)

end WantedExt.Biology.Ecology.SterileInsectIntegrodifferenceWanted
