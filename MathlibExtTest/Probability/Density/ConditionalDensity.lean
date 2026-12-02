/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Density.ConditionalDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for marginal and conditional densities

Uses of the marginal and conditional density theorems: the course forms of the marginal densities
(CDIS, Probabilités II, "Densités marginales") and of Bayes' formula for densities, the probability
of a rectangle from the conditional density, the conditional mean of a real pair, and the
independence of a pair whose joint density is a product.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathlibExtTest.Probability.Density.ConditionalDensity

variable {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [SFinite μ] [SFinite ν] {f : α × β → ℝ≥0∞}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}

/-- Use (marginal densities): if `(X, Y)` has density `f`, then `X` has density
`x ↦ ∫ f(x, y) dν(y)` and `Y` has density `y ↦ ∫ f(x, y) dμ(x)`. -/
example (hf : Measurable f) (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) ((μ.prod ν).withDensity f) P) :
    P.map X = μ.withDensity (fun x ↦ ∫⁻ y, f (x, y) ∂ν) ∧
      P.map Y = ν.withDensity (fun y ↦ ∫⁻ x, f (x, y) ∂μ) := by
  constructor
  · rw [← Measure.fst_map_prodMk₀ hXY.aemeasurable.fst hXY.aemeasurable.snd, hXY.map_eq,
      Measure.fst_withDensity_prod hf]
  · rw [← Measure.snd_map_prodMk₀ hXY.aemeasurable.fst hXY.aemeasurable.snd, hXY.map_eq,
      Measure.snd_withDensity_prod hf]

/-- Use (the course's setting): a pair of real random variables with a density `f` on `ℝ²`
with respect to Lebesgue measure. -/
example {X Y : Ω → ℝ} {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (volume.withDensity f) P) :
    ∀ᵐ x ∂P.map X, condDistrib Y X P x = volume.withDensity (condDensity volume f x) := by
  rw [Measure.volume_eq_prod] at hXY
  exact condDistrib_ae_eq_withDensity_condDensity hf hXY

/-- Use (the probability of a rectangle): `P(X ∈ B₁, Y ∈ B₂)` is
`∫_{B₁} (∫_{B₂} f_{Y | X = x}(y) dν(y)) f_X(x) dμ(x)`, the expectation formula for the indicator of
`B₁ × B₂`. No regularity of `β`, such as standard Borel, is needed. -/
example (hf : Measurable f) (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) ((μ.prod ν).withDensity f) P)
    {B₁ : Set α} {B₂ : Set β} (h₁ : MeasurableSet B₁) (h₂ : MeasurableSet B₂) :
    P.map (fun ω ↦ (X ω, Y ω)) (B₁ ×ˢ B₂) =
      ∫⁻ x in B₁, (∫⁻ y in B₂, condDensity ν f x y ∂ν) * ∫⁻ y, f (x, y) ∂ν ∂μ := by
  have hg : Measurable ((B₁ ×ˢ B₂).indicator (1 : α × β → ℝ≥0∞)) :=
    measurable_one.indicator (h₁.prod h₂)
  have h := lintegral_comp_eq_lintegral_condDensity hf hXY hg
  rw [← lintegral_map' hg.aemeasurable hXY.aemeasurable, lintegral_indicator_one (h₁.prod h₂)]
    at h
  rw [h, ← lintegral_indicator h₁]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ B₁
  · rw [indicator_of_mem hx, ← lintegral_indicator h₂]
    congr 1
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ B₂ <;> simp [hx, hy]
  · simp [hx]

/-- Use (conditional mean of a real pair): if `(X, Y)` has a density `f` on `ℝ²` and `Y` is
integrable, then `E(Y) = ∫ (∫ y f_{Y | X = x}(y) dy) f_X(x) dx`. -/
example {X Y : Ω → ℝ} {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (volume.withDensity f) P) (hY : Integrable Y P) :
    ∫ ω, Y ω ∂P = ∫ x, (∫ y, y * (condDensity volume f x y).toReal) *
      (∫⁻ y, f (x, y)).toReal := by
  rw [Measure.volume_eq_prod] at hXY
  exact integral_comp_eq_integral_condDensity hf hXY measurable_snd hY

/-- Use (Bayes' formula for densities): where `0 < f_X(x) < ∞`,
`f(x, y) / f_Y(y) = f_{Y | X = x}(y) f_X(x) / f_Y(y)`; the left side is the conditional density of
`X` given `Y = y`. This is `condDensity_mul_lintegral`. -/
example {x : α} (h0 : ∫⁻ y, f (x, y) ∂ν ≠ 0) (htop : ∫⁻ y, f (x, y) ∂ν ≠ ∞) (y : β) :
    f (x, y) / ∫⁻ x', f (x', y) ∂μ =
      condDensity ν f x y * (∫⁻ y', f (x, y') ∂ν) / ∫⁻ x', f (x', y) ∂μ := by
  rw [condDensity_mul_lintegral h0 htop]

/-- Use (a product density gives independence): if the joint density is `p(x) q(y)`, with `p`
finite and `q` a probability density, the conditional density of `Y` given `X = x` is `q` for
almost every `x`, so `X` and `Y` are independent. -/
example [StandardBorelSpace β] [Nonempty β] [SigmaFinite ν] {p : α → ℝ≥0∞} {q : β → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable q)
    (hptop : ∀ x, p x ≠ ∞) (hq1 : ∫⁻ y, q y ∂ν = 1)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) ((μ.prod ν).withDensity fun z ↦ p z.1 * q z.2) P) :
    IndepFun X Y P := by
  have hf : Measurable fun z : α × β ↦ p z.1 * q z.2 :=
    (hp.comp measurable_fst).mul (hq.comp measurable_snd)
  have hmarg : ∀ x, ∫⁻ y, p x * q y ∂ν = p x := fun x ↦ by
    rw [lintegral_const_mul _ hq, hq1, mul_one]
  have hPX : P.map X = μ.withDensity p := by
    rw [← Measure.fst_map_prodMk₀ hXY.aemeasurable.fst hXY.aemeasurable.snd, hXY.map_eq,
      Measure.fst_withDensity_prod hf]
    simp only [hmarg]
  refine (indepFun_iff_exists_condDensity_ae_eq hf hXY).2 ⟨q, ?_⟩
  rw [hPX, ae_withDensity_iff hp]
  refine Filter.Eventually.of_forall fun x hx0 ↦ Filter.Eventually.of_forall fun y ↦ ?_
  simp only [condDensity, hmarg]
  exact ((ENNReal.eq_div_iff hx0 (hptop x)).2 rfl).symm

end MathlibExtTest.Probability.Density.ConditionalDensity
