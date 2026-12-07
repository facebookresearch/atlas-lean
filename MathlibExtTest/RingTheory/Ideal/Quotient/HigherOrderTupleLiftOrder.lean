/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.HigherOrderTupleLiftOrder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber

/-! # Strict order relaxation and mixed directions over `ZMod 8` -/

noncomputable section

open Ideal.Quotient
open scoped BigOperators

namespace HigherOrderTupleLiftOrderTest

private abbrev B := ZMod 8
private abbrev R := DualNumber B
private abbrev I : Ideal R := TrivSqZeroExt.kerIdeal B B
private theorem ideal_sq : I ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq _ _

private def four : R := TrivSqZeroExt.inl (4 : B)
private def eps : R := TrivSqZeroExt.inr (1 : B)
private def delta : R := TrivSqZeroExt.inr (4 : B)
private theorem eps_sq : eps * eps = 0 := TrivSqZeroExt.inr_mul_inr _ _ _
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
  (by decide : (4 : B) ≠ 0) (congrArg (fun a : R ↦ a.snd) h)

private def values (i : Bool) : R := if i then 0 else four
private def q (i : Bool) : R ⧸ I := mk I (values i)
private def base : WordZeroLift 1 I q :=
  ⟨values, fun _ ↦ rfl, fun w ↦ by
    rw [Fin.prod_univ_two]
    cases w 0 <;> cases w 1 <;> simp [values, four_sq]⟩

private def longerValues (i : Bool) : R := if i then eps else four
private def longer : WordZeroLift 2 I q :=
  ⟨longerValues, fun i ↦ by
    cases i <;> simp [longerValues, q, values, eq_zero_iff_mem.mpr eps_mem], fun w ↦ by
    rw [Fin.prod_univ_three]
    have h₁ : four * eps * four = 0 := by rw [mul_right_comm, four_sq, zero_mul]
    have h₂ : eps * four * four = 0 := by rw [mul_assoc, four_sq, mul_zero]
    have h₃ : four * eps * eps = 0 := by rw [mul_assoc, eps_sq, mul_zero]
    have h₄ : eps * four * eps = 0 := by rw [mul_comm eps four, h₃]
    cases w 0 <;> cases w 1 <;> cases w 2 <;>
      simp [longerValues, four_sq, eps_sq, h₁, h₂, h₃, h₄]⟩

private abbrev shortWord : Fin 2 → Bool := ![false, true]
private abbrev longWord : Fin 3 → Bool := ![false, false, true]
private abbrev h : 1 ≤ 2 := by decide

example : (∏ j, longer.1 (shortWord j)) = delta := by
  rw [Fin.prod_univ_two]
  exact four_eps

example : longer ∉ Set.range (wordZeroLiftOrderInclusion (I := I) (q := q) h) := by
  rintro ⟨b, hb⟩
  have hz : (∏ j, longer.1 (shortWord j)) = 0 :=
    (congrArg (fun z : WordZeroLift 2 I q ↦ ∏ j, z.1 (shortWord j)) hb).symm.trans
      (b.2.2 shortWord)
  rw [Fin.prod_univ_two] at hz
  exact delta_ne_zero (four_eps.symm.trans hz)

example : (((wordZeroLiftTranslation ideal_sq (wordZeroLiftOrderInclusion h base)).symm
    longer).1 true : R) = eps := by
  rw [wordZeroLiftTranslation_symm_apply, wordZeroLiftOrderInclusion_apply]
  change eps - 0 = eps
  exact sub_zero _

private def direction (z : I) (i : Bool) : I := if i then z else 0

private theorem short_correction (z : I) (w : Fin 2 → Bool) :
    wordCorrection base.1 (direction z) w =
      (direction z (w 0) : R) * values (w 1) + (direction z (w 1) : R) * values (w 0) := by
  rw [wordCorrection, Fin.sum_univ_two]
  have h₀ : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h₁ : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [h₀, h₁, Finset.prod_singleton, Finset.prod_singleton]
  rfl

private abbrev dz : I := ⟨delta, delta_mem⟩
private abbrev ez : I := ⟨eps, eps_mem⟩

private def good : (wordCorrectionAddHom 1 I base.1).ker := ⟨direction dz, by
  change wordCorrectionAddHom 1 I base.1 (direction dz) = 0
  funext w
  rw [wordCorrectionAddHom_apply, short_correction]
  cases w 0 <;> cases w 1 <;> simp [direction, values, mul_comm delta four, four_delta]⟩

example : wordCorrection base.1 (direction ez) shortWord = delta := by
  rw [short_correction]
  change (0 : R) * 0 + eps * four = delta
  rw [zero_mul, zero_add, mul_comm, four_eps]

example : wordCorrection base.1 (direction ez) longWord = 0 := by
  rw [wordCorrection, Fin.sum_univ_three]
  have he : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  change (0 : R) * _ + 0 * _ + eps * (∏ j ∈ (Finset.univ.erase 2 : Finset (Fin 3)),
    base.1 (longWord j)) = 0
  rw [he, Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
    Finset.prod_singleton]
  change (0 : R) * _ + 0 * _ + eps * (four * four) = 0
  simp only [four_sq, mul_zero, zero_mul, add_zero]

example : ((wordZeroDirectionOrderInclusion ideal_sq h base good).1 false : R) = 0 ∧
    ((wordZeroDirectionOrderInclusion ideal_sq h base good).1 true : R) = delta :=
  ⟨rfl, rfl⟩

example : wordZeroLiftOrderInclusion h (wordZeroLiftTranslation ideal_sq base good) =
    wordZeroLiftTranslation ideal_sq (wordZeroLiftOrderInclusion h base)
      (wordZeroDirectionOrderInclusion ideal_sq h base good) :=
  wordZeroLiftOrderInclusion_translation ideal_sq h base good

example : (wordZeroLiftOrderInclusion h (wordZeroLiftTranslation ideal_sq base good)).1 true =
    delta := by
  rw [wordZeroLiftOrderInclusion_apply, wordZeroLiftTranslation_apply]
  exact zero_add _

example : (wordZeroLiftTranslation ideal_sq (wordZeroLiftOrderInclusion h base)
    (wordZeroDirectionOrderInclusion ideal_sq h base good)).1 true = delta := by
  refine (wordZeroLiftTranslation_apply ideal_sq (wordZeroLiftOrderInclusion h base)
    (wordZeroDirectionOrderInclusion ideal_sq h base good) true).trans ?_
  rw [wordZeroLiftOrderInclusion_apply, wordZeroDirectionOrderInclusion_apply]
  exact zero_add _

end HigherOrderTupleLiftOrderTest
