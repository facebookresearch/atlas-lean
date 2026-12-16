/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.ChenSteinPoissonApproximationDefs
import Mathlib.Analysis.Real.Cardinality

namespace MathlibExtTest.Probability.ChenSteinPoissonApproximationDefs

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open ProbabilityTheory.ChenStein

/-! ### Means of variables with values in `{0, 1}` -/

/-- The variable equal to `1` everywhere. -/
private def one (_ : Unit) (_ : Bool) : ℕ := 1

/-- Under a Dirac mass the mean of the variable equal to `1` is `1`, so `pr_le_one` is sharp. -/
example : pr (Measure.dirac true) one () = 1 := by
  simp [pr, one]

example : pr (Measure.dirac true) one () ≤ 1 :=
  pr_le_one (fun _ _ => le_rfl) ()

/-- `pr_le_one` also takes the zero measure, which is not a probability measure. -/
example (X : Unit → Bool → ℕ) (hX : ∀ a ω, X a ω ≤ 1) : pr (0 : Measure Bool) X () ≤ 1 :=
  pr_le_one hX ()

/-- Under three times a Dirac mass, a finite measure that is not a probability measure, the mean
of the variable equal to `1` is `3`: it is finite, as `pr_ne_top` says, but not at most `1`. -/
example : pr ((3 : ℝ≥0) • Measure.dirac true) one () = 3 := by
  simp [pr, one]

example : pr ((3 : ℝ≥0) • Measure.dirac true) one () ≠ ∞ :=
  pr_ne_top (fun _ _ => le_rfl) ()

/-! ### Countability of the index set -/

/-- No dependent Bernoulli setting is indexed by the real numbers. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → ℕ) (B : ℝ → Set ℝ) :
    ¬ BernoulliSetting P X B := fun hX =>
  Cardinal.not_countable_real (Set.countable_univ_iff.mpr hX.countable)

/-! ### Countable sums of natural numbers in `ℕ∞` -/

/-- A finite sum keeps its value: `0 + 1 + 2 = 3`. -/
example : ((∑' i : Fin 3, ((i : ℕ) : ℕ∞) : ℕ∞) : ℝ≥0∞) = 3 := by
  rw [toENNReal_tsum, tsum_fintype, Fin.sum_univ_three]
  norm_num

/-- An infinite sum of ones is `∞` in both places. -/
example : ((∑' _ : ℕ, (1 : ℕ∞) : ℕ∞) : ℝ≥0∞) = ∞ := by
  rw [toENNReal_tsum]
  simp

/-- The finite part of `0 + 1 + 2` is `3`. -/
example : (((∑' i : Fin 3, ((i : ℕ) : ℕ∞)).toNat : ℕ) : ℝ) = 3 := by
  rw [toNat_tsum_natCast, tsum_fintype, Fin.sum_univ_three]
  norm_num

/-- An infinite sum of ones has finite part `0`, and so has the real series, which diverges. -/
example : (((∑' _ : ℕ, ((1 : ℕ) : ℕ∞)).toNat : ℕ) : ℝ) = 0 := by
  rw [toNat_tsum_natCast]
  simp [tsum_const]

/-- The number of events, among countably many measurable ones, that occur is measurable. -/
example {Ω : Type*} [MeasurableSpace Ω] (A : ℕ → Set Ω) (hA : ∀ i, MeasurableSet (A i)) :
    Measurable fun ω => ∑' i, (((A i).indicator (fun _ => (1 : ℕ)) ω : ℕ) : ℕ∞) :=
  measurable_tsum_natCast fun i => measurable_const.indicator (hA i)

/-! ### Countable sums with finite total mean

For events `A_i` with `∑ P(A_i) < ∞`, the indicators of the events have finite total mean. -/

/-- The mean of the indicator of a measurable event, with values in `ℕ`, is its probability. -/
private theorem lintegral_indicator_natCast {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A : Set Ω} (hA : MeasurableSet A) :
    ∫⁻ ω, ((A.indicator (fun _ => (1 : ℕ)) ω : ℕ) : ℝ≥0∞) ∂P = P A := by
  have h : (fun ω => ((A.indicator (fun _ => (1 : ℕ)) ω : ℕ) : ℝ≥0∞)) = A.indicator 1 := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [h, lintegral_indicator_one hA]

/-- Almost surely only finitely many of the events occur (the first Borel–Cantelli lemma, as a
count). -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hsum : ∑' i, P (A i) ≠ ∞) :
    ∀ᵐ ω ∂P, ∑' i, (((A i).indicator (fun _ => (1 : ℕ)) ω : ℕ) : ℝ≥0∞) ≠ ∞ :=
  ae_tsum_natCast_ne_top (fun i => measurable_const.indicator (hA i))
    (by simpa only [lintegral_indicator_natCast P (hA _)] using hsum)

/-- The number of events that occur, read as `0` where it is infinite, is integrable. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hsum : ∑' i, P (A i) ≠ ∞) :
    Integrable (fun ω => ((∑' i, (((A i).indicator (fun _ => (1 : ℕ)) ω : ℕ) : ℕ∞)).toNat : ℝ))
      P :=
  integrable_toNat_tsum_natCast (fun i => measurable_const.indicator (hA i))
    (by simpa only [lintegral_indicator_natCast P (hA _)] using hsum)

/-- Without a finite total mean the conclusion can fail: under a Dirac mass, infinitely many
variables equal to `1` have an infinite sum everywhere. -/
example : ¬ ∀ᵐ _ω ∂(Measure.dirac ()), ∑' _ : ℕ, ((1 : ℕ) : ℝ≥0∞) ≠ ∞ := by
  rw [ae_dirac_iff MeasurableSet.of_discrete]
  simp

/-! ### A bounded factor measurable for a sub-σ-algebra -/

/-- With the trivial σ-algebra the conditional expectation is the mean, so for a constant factor
`c` the bound reads `|∫ c ψ dP| ≤ |c| |∫ ψ dP|`. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ψ : Ω → ℝ}
    (hψ : Integrable ψ P) (c : ℝ) :
    ‖∫ ω, c * ψ ω ∂P‖ₑ ≤ ENNReal.ofReal |c| * ‖∫ ω, ψ ω ∂P‖ₑ := by
  have h := eNorm_integral_mul_le_lintegral_condExp (m := ⊥) bot_le
    (stronglyMeasurable_const (b := c)) (fun _ => le_rfl) hψ
  simpa [condExp_bot] using h

/-- With the whole σ-algebra the conditional expectation is the function itself, and the bound is
`|∫ φ ψ dP| ≤ C ∫ |ψ| dP`. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {φ ψ : Ω → ℝ}
    (hφ : StronglyMeasurable φ) {C : ℝ} (hφC : ∀ ω, |φ ω| ≤ C) (hψm : StronglyMeasurable ψ)
    (hψ : Integrable ψ P) :
    ‖∫ ω, φ ω * ψ ω ∂P‖ₑ ≤ ENNReal.ofReal C * ∫⁻ ω, ‖ψ ω‖ₑ ∂P := by
  have h := eNorm_integral_mul_le_lintegral_condExp le_rfl hφ hφC hψ
  rwa [condExp_of_stronglyMeasurable le_rfl hψm hψ] at h

/-! ### The contribution of one index to the Chen–Stein coefficients

One index whose variable always equals `1`, under a Dirac mass, with itself as its neighbourhood:
its mean is `1`, it has no other neighbour, and its variable minus its mean is `0`. -/

section IndexCost

open WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted (b₁ b₂)

/-- The mean of the variable that always equals `1` under a Dirac mass is `1`. -/
private theorem pr_dirac_one :
    pr (Measure.dirac ()) (fun (_ : Unit) (_ : Unit) => 1) () = 1 := by
  simp [pr]

/-- The index contributes `2 · 1 · 1 = 2`, and the other two terms vanish. -/
private theorem indexCost_dirac_one :
    indexCost (Measure.dirac ()) (fun (_ : Unit) (_ : Unit) => 1) (fun _ => {()}) () = 2 := by
  have h0 : (fun _ : Unit => ((1 : ℕ) : ℝ) - (1 : ℝ≥0∞).toReal) = 0 := by
    funext ω
    simp
  simp only [indexCost, pr_dirac_one, h0, condExp_zero, Pi.zero_apply, eNorm_zero,
    lintegral_zero, add_zero]
  simp [pr_dirac_one]

example : indexCost (Measure.dirac ()) (fun (_ : Unit) (_ : Unit) => 1) (fun _ => {()}) () = 2 :=
  indexCost_dirac_one

/-- Summed over the single index, the contributions give `2 b₁ + 2 b₂ + b₃ = 2`. -/
example : 2 * b₁ (Measure.dirac ()) (fun (_ : Unit) (_ : Unit) => 1) (fun _ => {()}) +
    2 * b₂ (Measure.dirac ()) (fun (_ : Unit) (_ : Unit) => 1) (fun _ => {()}) +
    b₃ (Measure.dirac ()) (fun (_ : Unit) (_ : Unit) => 1) (fun _ => {()}) = 2 := by
  rw [← tsum_indexCost, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  exact indexCost_dirac_one

end IndexCost

end MathlibExtTest.Probability.ChenSteinPoissonApproximationDefs
