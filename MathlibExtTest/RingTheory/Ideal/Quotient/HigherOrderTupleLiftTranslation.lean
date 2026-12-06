/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.HigherOrderTupleLiftTranslation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber

/-! # A repeated-label obstruction to cubic lift translation -/

noncomputable section

open Ideal.Quotient
open scoped BigOperators

namespace HigherOrderTupleLiftTranslationTest

private abbrev B := ZMod 27
private abbrev R := DualNumber B
private abbrev I : Ideal R := TrivSqZeroExt.kerIdeal B B
private theorem ideal_sq : I ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq _ _

private def three : R := TrivSqZeroExt.inl (3 : B)
private def eps : R := TrivSqZeroExt.inr (1 : B)
private def moved : R := ⟨3, 1⟩
private theorem three_add_eps : three + eps = moved := rfl
private theorem eps_mem : eps ∈ I := (TrivSqZeroExt.mem_kerIdeal_iff_inr _ _ _).mpr rfl
private theorem eps_ne_zero : eps ≠ 0 := by
  intro h
  exact (by decide : (1 : B) ≠ 0) (congrArg (fun x : R ↦ x.snd) h)

private theorem three_cube : three * three * three = 0 := by
  apply TrivSqZeroExt.ext
  · change (3 : B) * 3 * 3 = 0
    decide
  · change ((3 : B) * 3) * 0 + (3 * 0 + 0 * 3) * 3 = 0
    decide

private theorem moved_cube : moved * moved * moved = 0 := by
  apply TrivSqZeroExt.ext
  · change (3 : B) * 3 * 3 = 0
    decide
  · change ((3 : B) * 3) * 1 + (3 * 1 + 1 * 3) * 3 = 0
    decide

private def q (_ : Bool) : R ⧸ I := mk I three
private abbrev Fiber := WordZeroLift 2 I q

private def b : Fiber := ⟨fun _ ↦ three, fun _ ↦ rfl, fun _ ↦ by
  rw [Fin.prod_univ_three]
  exact three_cube⟩

private def c : Fiber := ⟨fun _ ↦ moved, fun _ ↦ by
  change mk I moved = mk I three
  rw [← three_add_eps, map_add, eq_zero_iff_mem.mpr eps_mem, add_zero],
  fun _ ↦ by rw [Fin.prod_univ_three]; exact moved_cube⟩

private def goodDir (_ : Bool) : I := ⟨eps, eps_mem⟩
private def badDir (j : Bool) : I := if j then 0 else ⟨eps, eps_mem⟩
private abbrev M := wordCorrectionAddHom 2 I b.1

private theorem read_sum (t : Bool → I) (w : Fin 3 → Bool) : M t w =
    (t (w 0) : R) * three ^ 2 + (t (w 1) : R) * three ^ 2 + (t (w 2) : R) * three ^ 2 := by
  simp only [wordCorrectionAddHom_apply, wordCorrection, b, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [Fin.sum_univ_three]

private theorem eps_mul_three_sq : eps * three ^ 2 = (TrivSqZeroExt.inr (9 : B) : R) := by
  apply TrivSqZeroExt.ext
  · change 0 * ((3 : B) * 3) = 0
    decide
  · change 0 * (3 * 0 + 0 * 3) + 1 * ((3 : B) * 3) = 9
    decide

private theorem three_nines : (TrivSqZeroExt.inr (9 : B) : R) + TrivSqZeroExt.inr 9 +
    TrivSqZeroExt.inr 9 = 0 := by
  apply TrivSqZeroExt.ext
  · rfl
  · change (9 : B) + 9 + 9 = 0
    decide

private def good : M.ker := ⟨goodDir, by
  change M goodDir = 0
  funext w
  rw [read_sum]
  change eps * three ^ 2 + eps * three ^ 2 + eps * three ^ 2 = 0
  simp only [eps_mul_three_sq, three_nines]⟩

example (i : Bool) : M badDir (fun _ ↦ i) = 0 := by
  rw [read_sum]
  cases i
  · change eps * three ^ 2 + eps * three ^ 2 + eps * three ^ 2 = 0
    simp only [eps_mul_three_sq, three_nines]
  · change (0 : R) * three ^ 2 + 0 * three ^ 2 + 0 * three ^ 2 = 0
    simp

private abbrev repeatedWord : Fin 3 → Bool := ![false, false, true]
private abbrev otherWord : Fin 3 → Bool := ![false, true, true]

example : (M badDir repeatedWord).snd = 18 := by
  rw [read_sum]
  change (eps * three ^ 2 + eps * three ^ 2 + 0 * three ^ 2).snd = 18
  rw [eps_mul_three_sq, zero_mul, add_zero]
  change (9 : B) + 9 = 18
  decide

example : (M badDir otherWord).snd = 9 := by
  rw [read_sum]
  change (eps * three ^ 2 + 0 * three ^ 2 + 0 * three ^ 2).snd = 9
  rw [eps_mul_three_sq, zero_mul, add_zero, add_zero]
  rfl

example : badDir ∉ M.ker := by
  intro h
  have hz : M badDir = 0 := h
  have hr := congrArg (fun x : R ↦ x.snd) (congrFun hz repeatedWord)
  rw [read_sum] at hr
  change (eps * three ^ 2 + eps * three ^ 2 + 0 * three ^ 2).snd = 0 at hr
  rw [eps_mul_three_sq, zero_mul, add_zero] at hr
  exact (by decide : (9 : B) + 9 ≠ 0) hr

example (i : Bool) : (wordZeroLiftTranslation ideal_sq b good).1 i = moved := by
  rw [wordZeroLiftTranslation_apply]
  exact three_add_eps

example (i : Bool) : (((wordZeroLiftTranslation ideal_sq b).symm c).1 i : R) = eps := by
  rw [wordZeroLiftTranslation_symm_apply]
  change moved - three = eps
  rw [← three_add_eps, add_sub_cancel_left]

example : c ≠ b := by
  intro h
  have hr := congrArg (fun z : Fiber ↦ z.1 false) h
  change moved = three at hr
  rw [← three_add_eps] at hr
  exact eps_ne_zero (add_left_cancel (hr.trans (add_zero three).symm))

end HigherOrderTupleLiftTranslationTest
