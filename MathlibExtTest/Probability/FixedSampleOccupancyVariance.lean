/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FixedSampleOccupancyVariance
import Mathlib.Probability.UniformOn
import Mathlib.Tactic

/-!
# Fixed sample size versus independent boxes

Two fair draws give an exact small instance. For the entire birthday family, the corrected
bound keeps the variance strictly below one while the expected number of singletons grows.
-/

noncomputable section

namespace MathlibExtTest.FixedSampleOccupancyVariance

open ProbabilityTheory ProbabilityTheory.FixedOccupancy MeasureTheory Finset

private def twoDraw (z : Fin 2 × Fin 2) : Fin 2 → Fin 2 := ![z.1, z.2]
private def fair := uniformOn (Set.univ : Set (Fin 2 × Fin 2))

private lemma uniform_mean (g : Fin 2 × Fin 2 → ℝ) :
    (∫ z, g z ∂fair) = (g (0, 0) + g (0, 1) + g (1, 0) + g (1, 1)) / 4 := by
  have : IsProbabilityMeasure fair := by unfold fair; infer_instance
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  simp [fair, measureReal_def, uniformOn_univ, Fin.sum_univ_two]; ring

private lemma k_val (a b : Fin 2) : distinctCount (twoDraw (a, b)) = if a = b then 1 else 2 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [distinctCount, twoDraw, Fin.univ_succ, Finset.image_insert]

private lemma loss_val (a b : Fin 2) : replacementLoss (fun _ ↦ 1 / 2) (twoDraw (a, b)) =
    if a = b then 0 else 1 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [replacementLoss, twoDraw, Fin.sum_univ_two, Fin.univ_succ]

example : (∫ z, distinctCount (twoDraw z) ∂fair) = 3 / 2 ∧
    variance (fun z ↦ distinctCount (twoDraw z)) fair = 1 / 4 ∧
    (∫ z, replacementLoss (fun _ ↦ 1 / 2) (twoDraw z) ∂fair) = 1 / 2 ∧
    pairDeficit 2 (1 / 2) (1 / 2) + pairDeficit 2 (1 / 2) (1 / 2) = 1 / 8 := by
  have mean : (∫ z, distinctCount (twoDraw z) ∂fair) = 3 / 2 := by
    rw [uniform_mean]; norm_num [k_val]
  refine ⟨mean, ?_, ?_, by norm_num [pairDeficit]⟩
  · rw [variance_eq_integral (measurable_of_countable _).aemeasurable, mean, uniform_mean]
    norm_num [k_val]
  · rw [uniform_mean]; norm_num [loss_val]

-- The pointwise correction does not require probability weights: label 0 is repeated,
-- label 1 is a singleton, and its weight is subtracted exactly once.
example : let x : Fin 3 → Fin 2 := ![0, 0, 1]
    let p : Fin 2 → ℝ := ![-2, 5]
    replacementLoss p x + 5 = singletonCount x * ∑ a ∈ univ.image x, p a := by
  intro x p
  have h := replacementLoss_add_singletonMass p x
  have unique : univ.filter (fun i ↦ x i ∉ (univ.erase i).image x) = {2} := by decide
  simpa only [unique, sum_singleton, x, p, Matrix.cons_val] using h

private def boxes (k : ℕ) : Finset ℕ := range ((k + 1) ^ 2)
private def urn (k : ℕ) := uniformOn (boxes k : Set ℕ)

private instance (k : ℕ) : IsProbabilityMeasure (urn k) :=
  isProbabilityMeasure_uniformOn (boxes k).finite_toSet ⟨0, mem_range.mpr (by positivity)⟩

private lemma atom_bound (k a : ℕ) : (urn k).real {a} ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
  rw [measureReal_def, urn, ← coe_singleton]
  rw [uniformOn_apply_finset, ENNReal.toReal_div]; simp only [ENNReal.toReal_natCast]
  rw [show (boxes k).card = (k + 1) ^ 2 from card_range _]; push_cast
  gcongr; exact_mod_cast (show ((boxes k) ∩ {a}).card ≤ 1 by
    simpa using card_le_card (inter_subset_right : (boxes k) ∩ {a} ⊆ {a}))

-- An actual birthday family: k+1 balls, (k+1)^2 equiprobable boxes.
example (k : ℕ) : let μ := Measure.pi (fun _ : Fin (k + 1) ↦ urn k)
    variance distinctCount μ < 1 ∧ (k : ℝ) ≤ ∫ x, singletonCount x ∂μ := by
  let μ := Measure.pi (fun _ : Fin (k + 1) ↦ urn k)
  let X (i : Fin (k + 1)) (x : Fin (k + 1) → ℕ) := x i
  have hi : iIndepFun X μ := iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have h := birthday_bounds (urn k) (atom_bound k) X hi (measurePreserving_eval _)
  have pos : 0 < (k : ℝ) + 1 := by positivity
  refine ⟨h.1.trans_lt ?_, le_trans ?_ h.2⟩
  · field_simp [pos.ne']; nlinarith
  · field_simp [pos.ne']; nlinarith


-- Two positive-mass labels rule out the Poisson doubling equality at positive fixed size.
example {n : ℕ} (hn : n ≠ 0) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (h0 : ν.real {0} = 1 / 2) (h1 : ν.real {1} = 1 / 2)
    (X : Fin n → Ω → ℕ) (hi : iIndepFun X μ) (hx : ∀ i, MeasurePreserving (X i) μ ν)
    (Y : Fin (2 * n) → Ω' → ℕ) (hj : iIndepFun Y μ')
    (hy : ∀ i, MeasurePreserving (Y i) μ' ν) :
    variance (fun ω ↦ distinctCount (fun i ↦ X i ω)) μ <
      (∫ ω, distinctCount (fun i ↦ Y i ω) ∂μ') - ∫ ω, distinctCount (fun i ↦ X i ω) ∂μ := by
  refine lt_of_le_of_ne (variance_doubling_gap ν X hi hx Y hj hy).1 fun eq ↦ ?_
  have H := ((variance_eq_doubling_iff ν X hi hx Y hj hy).mp eq).resolve_left hn
  have h := H 0 1 (by decide); norm_num [h0, h1] at h

end MathlibExtTest.FixedSampleOccupancyVariance
