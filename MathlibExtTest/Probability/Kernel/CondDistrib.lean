/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Kernel.CondDistrib
public import MathlibExt.Probability.Statistics.LinearModel.RandomDesign
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Tests for conditional distributions of functions of a pair

The CDIS course's conditional transfer (Probabilités III, "Transfert conditionnel") for real
variables, in its expectation form and in its independent form, and the conditional probability
of an event `{Y ∈ B}` as a conditional Lebesgue expectation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathlibExtTest.Probability.Kernel.CondDistrib

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}

/-- Use: the course's conditional transfer in expectation form. For almost every `x`, the
conditional expectation of `g(X, Y)` given `X = x`, computed from the conditional law of `g(X, Y)`,
is `∫ g(x, y) P_{Y | X = x}(dy)`. No integrability is needed for this identity of Bochner
integrals. -/
example (hX : Measurable X) (hY : Measurable Y) {g : ℝ → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g)) :
    ∀ᵐ x ∂P.map X, ∫ z, z ∂condDistrib (fun ω ↦ g (X ω) (Y ω)) X P x =
      ∫ y, g x y ∂condDistrib Y X P x := by
  filter_upwards [ae_condDistrib_eq_map_condDistrib hX.aemeasurable hY.aemeasurable hg]
    with x hx
  have hgx : Measurable (g x) := hg.comp measurable_prodMk_left
  rw [hx, integral_map (f := fun z : ℝ ↦ z) hgx.aemeasurable aestronglyMeasurable_id]

/-- Use: when `X` and `Y` are independent, conditional transfer gives back
`ae_condDistrib_eq_map_of_indepFun`: given `X = x`, `g(X, Y)` has the law of `g(x, Y)`. -/
example (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P) {g : ℝ → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g)) :
    ∀ᵐ x ∂P.map X, condDistrib (fun ω ↦ g (X ω) (Y ω)) X P x = (P.map Y).map (g x) := by
  filter_upwards [ae_condDistrib_eq_map_condDistrib hX.aemeasurable hY.aemeasurable hg,
    condDistrib_ae_eq_const_of_indepFun hX.aemeasurable hXY ⟨hY.aemeasurable, rfl⟩] with x h1 h2
  rw [h1, h2, Kernel.const_apply]

/-- Use: the conditional probability of `{Y ∈ B}` given `X`, as a conditional Lebesgue
expectation, is `P_{Y | X}(B)` evaluated at `X`. -/
example (hX : Measurable X) (hY : Measurable Y) {B : Set ℝ} (hB : MeasurableSet B) :
    P⁻[fun ω ↦ B.indicator 1 (Y ω) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ condDistrib Y X P (X ω) B := by
  have h := condLExp_prod_ae_eq_lintegral_condDistrib (μ := P) hX hY.aemeasurable
    (f := fun p : ℝ × ℝ ↦ B.indicator 1 p.2) ((measurable_one.indicator hB).comp measurable_snd)
  filter_upwards [h] with ω hω
  rw [hω, lintegral_indicator_one hB]

end MathlibExtTest.Probability.Kernel.CondDistrib
