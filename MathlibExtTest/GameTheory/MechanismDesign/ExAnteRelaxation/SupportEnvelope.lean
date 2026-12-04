/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.SupportEnvelope
import Mathlib.Tactic.NormNum

/-! # A two-point law where flat continuation fails

The value is `1` or `3`, each with probability `1 / 2`. The support menu offers type `1` nothing
and type `3` the item at price `2`; it is incentive compatible and individually rational between
the two support types. Its flat continuation, the item at price `2` to every type `t ≥ 3`, is not
incentive compatible on `[0, 3]`: type `5 / 2` gains `1 / 2` by reporting `3`. So
`integral_payment_le_of_concave_general` does not apply to these rules, while
`integral_payment_le_of_concave_support` does.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.ExAnteRelaxation.SupportEnvelope

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

/-- The law `(δ₁ + δ₃) / 2`. -/
private noncomputable abbrev μ : Measure ℝ :=
  (2⁻¹ : ENNReal) • Measure.dirac 1 + (2⁻¹ : ENNReal) • Measure.dirac 3

private instance : IsProbabilityMeasure μ :=
  ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

open Classical in
private theorem μ_real {s : Set ℝ} (hs : MeasurableSet s) :
    μ.real s = (if (1 : ℝ) ∈ s then (2⁻¹ : ℝ) else 0) + (if (3 : ℝ) ∈ s then 2⁻¹ else 0) := by
  have hh : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h3 : (3 : ℝ) ∈ s <;>
    simp [measureReal_def, Measure.dirac_apply' _ hs, h1, h3, ENNReal.inv_two_add_inv_two, hh]

/-- The flat continuation of the support menu: the item at price `2` from type `3` on. -/
private noncomputable def Q (t : ℝ) : ℝ := if 3 ≤ t then 1 else 0

private noncomputable def P (t : ℝ) : ℝ := if 3 ≤ t then 2 else 0

private abbrev S : Set ℝ := {1, 3}

-- Flat continuation fails: type `5 / 2` prefers the option of type `3`.
example : ¬ IsIncentiveCompatibleOn Q P 0 3 := by
  intro h
  have := h 3 ⟨by norm_num, le_rfl⟩ (5 / 2) ⟨by norm_num, by norm_num⟩
  norm_num [Q, P, truthfulUtility] at this

private theorem hIC : ∀ s ∈ S, ∀ t ∈ S, t * Q s - P s ≤ truthfulUtility Q P t := by
  simp only [S, mem_insert_iff, mem_singleton_iff]
  rintro s (rfl | rfl) t (rfl | rfl) <;> norm_num [Q, P, truthfulUtility]

private theorem hQmem (t : ℝ) : Q t ∈ Icc (0 : ℝ) 1 := by
  unfold Q; split_ifs <;> norm_num

private theorem hQ : ∀ t ∈ S, Q t ∈ Icc (0 : ℝ) 1 := fun t _ => hQmem t

-- Individual rationality on the support, from the least support type `1`.
private theorem hIR : ∀ t ∈ S, 0 ≤ truthfulUtility Q P t :=
  truthfulUtility_nonneg_of_isLeast (m := 1) hIC (fun t ht => (hQ t ht).1)
    ⟨by simp [S], fun t ht => by rcases ht with rfl | rfl <;> norm_num⟩
    (by norm_num [Q, P, truthfulUtility])

private theorem μ_compl : μ Sᶜ = 0 := by
  simp [S, Measure.dirac_apply']

private theorem μ_Iio : μ (Iio 0) = 0 := by
  simp [Measure.dirac_apply' _ measurableSet_Iio]

/-- Every posted price earns at most `3 / 2` against `μ`. -/
private theorem μ_majorized (c : ℝ) (hc : 0 ≤ c) (q : ℝ) (_hq : q ∈ Icc (0 : ℝ) 1)
    (hcq : q ≤ μ.real (Ici c)) : c * q ≤ (fun _ : ℝ => (3 / 2 : ℝ)) q := by
  rw [μ_real measurableSet_Ici] at hcq
  simp only [mem_Ici] at hcq ⊢
  split_ifs at hcq with h1 h3 h3
  · nlinarith
  · linarith
  · nlinarith
  · nlinarith

private theorem integrable_P : Integrable P μ :=
  Integrable.of_bound (Measurable.ite measurableSet_Ici measurable_const measurable_const
    |>.aestronglyMeasurable) 2 (ae_of_all _ fun t => by unfold P; split_ifs <;> norm_num)

-- The support-only bound applies.
example : ∫ t, P t ∂μ ≤ (fun _ : ℝ => (3 / 2 : ℝ)) (∫ t, Q t ∂μ) :=
  integral_payment_le_of_concave_support μ_Iio μ_compl hIC hQ hIR integrable_P
    (concaveOn_const _ (convex_Icc 0 1)) μ_majorized

-- The menu earns `1`: type `3` buys at `2`.
example : ∫ t, P t ∂μ = 1 := by
  have : P = (Ici 3).indicator fun _ => (2 : ℝ) := by
    funext t; simp [P, Set.indicator, mem_Ici]
  rw [this, integral_indicator_const _ measurableSet_Ici, μ_real measurableSet_Ici]
  norm_num

-- The envelope mechanism agrees with the menu on the support and is incentive compatible at
-- every type.
example : envelopePay S Q P 3 = 2 ∧ envelopeAlloc S Q P 3 = 1 ∧
    IsIncentiveCompatibleOn (envelopeAlloc S Q P) (envelopePay S Q P) 0 3 := by
  refine ⟨?_, ?_, isIncentiveCompatibleOn_envelope hIC hQ hIR 0 3⟩
  · rw [envelopePay_of_mem hIC hQ hIR (by simp [S])]
    norm_num [P]
  · rw [envelopeAlloc_of_mem (by simp [S])]
    norm_num [Q]

/-! ### The auction form, with one bidder

The interim rules of the one-bidder mechanism `p t 0 = Q (t 0)`, `x t 0 = P (t 0)` are `Q` and
`P` themselves, so they are incentive compatible on the support `{1, 3}` and not on `[0, 3]`. -/

private noncomputable abbrev ν : Fin 1 → Measure ℝ := fun _ => μ

private theorem interim_eq (g : ℝ → ℝ) (s : ℝ) :
    (∫ t, g (Function.update t 0 s 0) ∂(Measure.pi ν)) = g s := by
  simp

example : ∫ t, ∑ i, P (t i) ∂(Measure.pi ν) ≤
    exAnteRevenue fun (_ : Fin 1) (_ : ℝ) => (3 / 2 : ℝ) := by
  have hQi : ∀ i, interimAlloc (Measure.pi ν) (fun t i => Q (t i)) i = Q := fun i => by
    funext s
    rw [Subsingleton.elim i 0]
    exact interim_eq Q s
  have hPi : ∀ i, interimPayment (Measure.pi ν) (fun t i => P (t i)) i = P := fun i => by
    funext s
    rw [Subsingleton.elim i 0]
    exact interim_eq P s
  refine integral_sum_payment_le_exAnteRevenue_support ν (fun _ => μ_Iio) (S := fun _ => S)
    (fun _ => μ_compl) (fun i => ?_) (fun t i => hQmem (t i)) (fun t => ?_) (fun i => ?_)
    (fun i => by rw [hQi, hPi]; exact hIC) (fun i => by rw [hQi, hPi]; exact hIR)
    (fun _ => concaveOn_const _ (convex_Icc 0 1)) (fun _ => μ_majorized)
    (bddAbove_exAnteValues fun _ => ⟨3 / 2, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)
  · exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).comp
      (measurable_pi_apply i)
  · simpa using (hQmem (t 0)).2
  · exact Integrable.of_bound (((Measurable.ite measurableSet_Ici measurable_const
      measurable_const).comp (measurable_pi_apply i)).aestronglyMeasurable) 2
      (ae_of_all _ fun t => by simp only [P]; split_ifs <;> norm_num)

end MathlibExtTest.GameTheory.MechanismDesign.ExAnteRelaxation.SupportEnvelope
