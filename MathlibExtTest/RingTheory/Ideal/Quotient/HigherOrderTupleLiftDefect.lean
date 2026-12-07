/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.HigherOrderTupleLiftDefect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber

/-! # Distinct mixed defects in a cubic lift fiber -/

noncomputable section

open Ideal.Quotient
open scoped BigOperators

namespace HigherOrderTupleLiftDefectTest

private abbrev B := ZMod 8
private abbrev R := DualNumber B
private abbrev I : Ideal R := TrivSqZeroExt.kerIdeal B B
private theorem ideal_sq : I ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq _ _

private def four : R := TrivSqZeroExt.inl (4 : B)
private def eps : R := TrivSqZeroExt.inr (1 : B)
private def delta : R := TrivSqZeroExt.inr (4 : B)
private theorem eps_sq : eps * eps = 0 := TrivSqZeroExt.inr_mul_inr _ _ _
private theorem delta_sq : delta * delta = 0 := TrivSqZeroExt.inr_mul_inr _ _ _
private theorem eps_mem : eps ∈ I := (TrivSqZeroExt.mem_kerIdeal_iff_inr _ _ _).mpr rfl
private theorem delta_mem : delta ∈ I := (TrivSqZeroExt.mem_kerIdeal_iff_inr _ _ _).mpr rfl

private theorem four_sq : four * four = 0 := by
  calc
    four * four = (TrivSqZeroExt.inl ((4 : B) * 4) : R) := TrivSqZeroExt.inl_mul_inl B _ _
    _ = 0 := by rw [show (4 : B) * 4 = 0 by decide, TrivSqZeroExt.inl_zero]

private theorem four_eps : four * eps = delta := by
  rw [four, eps, delta, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]

private theorem four_delta : four * delta = 0 := by
  rw [four, delta, TrivSqZeroExt.inl_mul_inr, smul_eq_mul,
    show (4 : B) * 4 = 0 by decide, TrivSqZeroExt.inr_zero]

private theorem delta_ne_zero : delta ≠ 0 := fun h ↦
  (by decide : (4 : B) ≠ 0) (congrArg (fun x : R ↦ x.snd) h)

private def values (i : Fin 3) : R := if i = 0 then four else 0
private def shifted (j : Fin 3) (z : R) (i : Fin 3) : R :=
  if i = 0 then four else if i = j then z else 0
private def q (i : Fin 3) : R ⧸ I := mk I (values i)

private theorem shifted_quotient (j : Fin 3) (z : R) (hz : z ∈ I) (i : Fin 3) :
    mk I (shifted j z i) = q i := by
  by_cases h : i = 0
  · simp [shifted, q, values, h]
  · change mk I (shifted j z i) = mk I (values i)
    rw [shifted, values, ite_eq_right h, ite_eq_right h]
    by_cases hj : i = j
    · rw [ite_eq_left hj, eq_zero_iff_mem.mpr hz, map_zero]
    · rw [ite_eq_right hj]

private def base : WordZeroLift 1 I q := ⟨values, fun _ ↦ rfl, fun w ↦ by
  rw [Fin.prod_univ_two]
  by_cases h₀ : w 0 = 0 <;> by_cases h₁ : w 1 = 0 <;> simp [values, h₀, h₁, four_sq]⟩

private def relaxed (j : Fin 3) : WordZeroLift 2 I q :=
  ⟨shifted j eps, shifted_quotient j eps eps_mem, fun w ↦ by
    rw [Fin.prod_univ_three]
    have choice (i : Fin 3) : shifted j eps i = 0 ∨ shifted j eps i = four ∨
        shifted j eps i = eps := by
      by_cases h : i = 0
      · exact Or.inr (Or.inl (ite_eq_left h))
      · rw [shifted, ite_eq_right h]
        by_cases hj : i = j <;> simp [hj]
    have h₁ : four * eps * four = 0 := by rw [mul_right_comm, four_sq, zero_mul]
    have h₂ : eps * four * four = 0 := by rw [mul_assoc, four_sq, mul_zero]
    have h₃ : four * eps * eps = 0 := by rw [mul_assoc, eps_sq, mul_zero]
    have h₄ : eps * four * eps = 0 := by rw [mul_comm eps four, h₃]
    rcases choice (w 0) with e₀ | ⟨e₀ | e₀⟩ <;>
      rcases choice (w 1) with e₁ | ⟨e₁ | e₁⟩ <;>
      rcases choice (w 2) with e₂ | ⟨e₂ | e₂⟩ <;>
      simp only [e₀, e₁, e₂, zero_mul, mul_zero, four_sq, eps_sq, h₁, h₂, h₃, h₄]⟩

private def retained : WordZeroLift 1 I q :=
  ⟨shifted 1 delta, shifted_quotient 1 delta delta_mem, fun w ↦ by
    rw [Fin.prod_univ_two]
    have choice (i : Fin 3) : shifted 1 delta i = 0 ∨ shifted 1 delta i = four ∨
        shifted 1 delta i = delta := by
      by_cases h : i = 0
      · exact Or.inr (Or.inl (ite_eq_left h))
      · by_cases hj : i = 1 <;> simp [shifted, h, hj]
    rcases choice (w 0) with e₀ | ⟨e₀ | e₀⟩ <;>
      rcases choice (w 1) with e₁ | ⟨e₁ | e₁⟩ <;>
      simp only [e₀, e₁, zero_mul, mul_zero, four_sq, delta_sq, four_delta, mul_comm delta four]⟩

private abbrev h : 1 ≤ 2 := by decide
private abbrev translation := wordZeroLiftTranslation ideal_sq (wordZeroLiftOrderInclusion h base)
private abbrev direction (j : Fin 3) : (wordCorrectionLinear 2 I base.1).ker :=
  translation.symm (relaxed j)
private abbrev defect := wordOrderDefect 1 2 I base.1
private abbrev w₁ : Fin 2 → Fin 3 := ![0, 1]
private abbrev w₂ : Fin 2 → Fin 3 := ![0, 2]

example : (∏ i, (relaxed 1).1 (w₁ i)) = delta ∧ (∏ i, (relaxed 1).1 (w₂ i)) = 0 := by
  constructor <;> rw [Fin.prod_univ_two]
  · exact four_eps
  · exact mul_zero _

example : (∏ i, (relaxed 2).1 (w₁ i)) = 0 ∧ (∏ i, (relaxed 2).1 (w₂ i)) = delta := by
  constructor <;> rw [Fin.prod_univ_two]
  · exact mul_zero _
  · exact four_eps

private theorem correction_two (t : Fin 3 → I) (w : Fin 2 → Fin 3) :
    wordCorrection base.1 t w = (t (w 0) : R) * values (w 1) + (t (w 1) : R) * values (w 0) := by
  rw [wordCorrection, Fin.sum_univ_two]
  have h₀ : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h₁ : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [h₀, h₁, Finset.prod_singleton, Finset.prod_singleton]
  rfl

private theorem first_defect : defect (direction 1) w₁ = delta := by
  rw [wordOrderDefect_apply]
  change wordCorrection base.1 (translation.symm (relaxed 1)).1 w₁ = _
  rw [correction_two, wordZeroLiftTranslation_symm_apply, wordZeroLiftTranslation_symm_apply,
    wordZeroLiftOrderInclusion_apply, wordZeroLiftOrderInclusion_apply]
  change (four - four) * 0 + (eps - 0) * four = delta
  rw [mul_zero, zero_add, sub_zero, mul_comm eps four, four_eps]

private theorem second_defect : defect (direction 2) w₁ = 0 := by
  rw [wordOrderDefect_apply]
  change wordCorrection base.1 (translation.symm (relaxed 2)).1 w₁ = _
  rw [correction_two, wordZeroLiftTranslation_symm_apply, wordZeroLiftTranslation_symm_apply,
    wordZeroLiftOrderInclusion_apply, wordZeroLiftOrderInclusion_apply]
  change (four - four) * 0 + (0 - 0) * four = 0
  rw [mul_zero, zero_add, sub_self, zero_mul]

example : defect.ker.mkQ (direction 1) ≠ 0 := by
  intro hz
  have hw := congrFun (LinearMap.mem_ker.mp ((Submodule.Quotient.mk_eq_zero _).mp hz)) w₁
  exact delta_ne_zero (first_defect.symm.trans hw)

example : defect.ker.mkQ (direction 1) ≠ defect.ker.mkQ (direction 2) := by
  intro he
  have hz : defect.ker.mkQ (direction 1 - direction 2) = 0 := by rw [map_sub, he, sub_self]
  have hw := congrFun (LinearMap.mem_ker.mp ((Submodule.Quotient.mk_eq_zero _).mp hz)) w₁
  rw [map_sub, Pi.sub_apply, first_defect, second_defect, sub_zero] at hw
  exact delta_ne_zero hw

example : defect (direction 1) w₁ = ∏ i, (relaxed 1).1 (w₁ i) :=
  wordOrderDefect_of_lift ideal_sq h base (relaxed 1) w₁

example : ((wordOrderDefectQuotientEquiv 1 2 I base.1
    (defect.ker.mkQ (direction 1))).1) w₁ = delta :=
  (congrFun (LinearMap.quotKerEquivRange_apply_mk defect (direction 1)) w₁).trans first_defect

private theorem second_defect_w₂ : defect (direction 2) w₂ = delta := by
  rw [wordOrderDefect_apply]
  change wordCorrection base.1 (translation.symm (relaxed 2)).1 w₂ = _
  rw [correction_two, wordZeroLiftTranslation_symm_apply, wordZeroLiftTranslation_symm_apply,
    wordZeroLiftOrderInclusion_apply, wordZeroLiftOrderInclusion_apply]
  change (four - four) * 0 + (eps - 0) * four = delta
  rw [mul_zero, zero_add, sub_zero, mul_comm eps four, four_eps]

example : ((wordOrderDefectQuotientEquiv 1 2 I base.1
    (defect.ker.mkQ (direction 2))).1) w₂ = delta :=
  (congrFun (LinearMap.quotKerEquivRange_apply_mk defect (direction 2)) w₂).trans second_defect_w₂

private abbrev retainedDirection :=
  wordZeroDirectionOrderInclusion ideal_sq h base ((wordZeroLiftTranslation ideal_sq base).symm
    retained)

example : (retainedDirection.1 1 : R) = delta := by
  rw [wordZeroDirectionOrderInclusion_apply, wordZeroLiftTranslation_symm_apply]
  change delta - 0 = delta
  exact sub_zero _

private abbrev retainedLinear : (wordCorrectionLinear 2 I base.1).ker := retainedDirection

example : defect retainedLinear w₁ = 0 := by
  rw [wordOrderDefect_apply, correction_two]
  change (retainedDirection.1 0 : R) * 0 + (retainedDirection.1 1 : R) * four = 0
  rw [mul_zero, zero_add, wordZeroDirectionOrderInclusion_apply,
    wordZeroLiftTranslation_symm_apply]
  change (delta - 0) * four = 0
  rw [sub_zero, mul_comm delta four, four_delta]

end HigherOrderTupleLiftDefectTest
