/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.SquareZeroTupleLiftTranslation
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.NormNum

/-! # Directions preserving diagonal and mixed products in iterated dual numbers -/

noncomputable section

open Ideal.Quotient

namespace SquareZeroTupleLiftTranslationTest

private abbrev Inner := DualNumber ℚ
private abbrev Outer := DualNumber Inner

local instance : CommRing Inner := TrivSqZeroExt.commRing
local instance : CommRing Outer := TrivSqZeroExt.commRing

private def inner : Inner := TrivSqZeroExt.inr 1
private def eps : Outer := TrivSqZeroExt.inl inner
private def eta : Outer := TrivSqZeroExt.inr 1
private def mixed : Outer := TrivSqZeroExt.inr inner
private abbrev I : Ideal Outer := TrivSqZeroExt.kerIdeal Inner Inner
private theorem ideal_sq : I ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq _ _

private theorem eps_sq : eps * eps = 0 := by
  have h : inner * inner = 0 := TrivSqZeroExt.inr_mul_inr ℚ _ _
  calc
    eps * eps = (TrivSqZeroExt.inl (inner * inner) : Outer) :=
      TrivSqZeroExt.inl_mul_inl Inner inner inner
    _ = 0 := by rw [h, TrivSqZeroExt.inl_zero]

private theorem eta_mem : eta ∈ I := (TrivSqZeroExt.mem_kerIdeal_iff_inr _ _ _).mpr rfl
private theorem mixed_mem : mixed ∈ I := (TrivSqZeroExt.mem_kerIdeal_iff_inr _ _ _).mpr rfl
private theorem mixed_sq : mixed * mixed = 0 := TrivSqZeroExt.inr_mul_inr _ _ _

private theorem eps_mul_eta : eps * eta = mixed := by
  rw [eps, eta, mixed, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]

private theorem eps_mul_mixed : eps * mixed = 0 := by
  have h : inner * inner = 0 := TrivSqZeroExt.inr_mul_inr ℚ _ _
  rw [eps, mixed, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, h, TrivSqZeroExt.inr_zero]

private theorem mixed_ne_zero : mixed ≠ 0 := by
  intro h
  have hread := congrArg (fun y : Outer ↦ y.snd.snd) h
  change (1 : ℚ) = 0 at hread
  norm_num at hread

private def values (i : Bool) : Outer := if i then 0 else eps
private def quotientValues (i : Bool) : Outer ⧸ I := mk I (values i)
private abbrev Fiber := PairwiseSquareZeroLift I quotientValues

private def b : Fiber := ⟨values, fun _ ↦ rfl, fun i j ↦ by
  cases i <;> cases j <;> simp [values, eps_sq]⟩

private def cValues (i : Bool) : Outer := if i then mixed else eps
private def c : Fiber := ⟨cValues, fun i ↦ by
  cases i <;> simp [cValues, quotientValues, values, eq_zero_iff_mem.mpr mixed_mem],
  fun i j ↦ by cases i <;> cases j <;>
    simp [cValues, eps_sq, mixed_sq, eps_mul_mixed, mul_comm mixed eps]⟩

private def goodDirection (i : Bool) : I := if i then ⟨mixed, mixed_mem⟩ else 0
private def badDirection (i : Bool) : I := if i then ⟨eta, eta_mem⟩ else 0

private def good : pairwiseSquareZeroDirections I b.1 := ⟨goodDirection, by
  change pairwiseSquareZeroMixedMap I b.1 goodDirection = 0
  funext ⟨i, j⟩
  cases i <;> cases j <;>
    simp [b, values, goodDirection, eps_mul_mixed]⟩

example (i : Bool) : pairwiseSquareZeroMixedMap I b.1 badDirection (i, i) = 0 := by
  cases i <;> simp [b, values, badDirection]

private theorem bad_mixed :
    pairwiseSquareZeroMixedMap I b.1 badDirection (false, true) = mixed := by
  rw [pairwiseSquareZeroMixedMap_apply]
  change eps * eta + 0 * 0 = mixed
  rw [eps_mul_eta, zero_mul, add_zero]

example : badDirection ∉ pairwiseSquareZeroDirections I b.1 := by
  intro h
  have hz : pairwiseSquareZeroMixedMap I b.1 badDirection = 0 := h
  exact mixed_ne_zero (bad_mixed.symm.trans (congrFun hz (false, true)))

example : c ≠ b := by
  intro h
  exact mixed_ne_zero (congrArg (fun z : Fiber ↦ z.1 true) h)

example : (pairwiseSquareZeroLiftTranslation ideal_sq b good).1 false = eps := by
  rw [pairwiseSquareZeroLiftTranslation_apply]
  change eps + 0 = eps
  exact add_zero _

example : (pairwiseSquareZeroLiftTranslation ideal_sq b good).1 true = mixed := by
  rw [pairwiseSquareZeroLiftTranslation_apply]
  change 0 + mixed = mixed
  exact zero_add _

example : (((pairwiseSquareZeroLiftTranslation ideal_sq b).symm c).1 false : Outer) = 0 := by
  rw [pairwiseSquareZeroLiftTranslation_symm_apply]
  change eps - eps = 0
  exact sub_self _

example : (((pairwiseSquareZeroLiftTranslation ideal_sq b).symm c).1 true : Outer) = mixed := by
  rw [pairwiseSquareZeroLiftTranslation_symm_apply]
  change mixed - 0 = mixed
  exact sub_zero _

example : (((pairwiseSquareZeroLiftTranslation ideal_sq c).symm b).1 true : Outer) = -mixed := by
  rw [pairwiseSquareZeroLiftTranslation_symm_apply]
  change 0 - mixed = -mixed
  exact zero_sub _

example : ((pairwiseSquareZeroLiftTranslation ideal_sq c).symm b).1 =
    ((pairwiseSquareZeroLiftTranslation ideal_sq b).symm b).1 -
      ((pairwiseSquareZeroLiftTranslation ideal_sq b).symm c).1 :=
  pairwiseSquareZeroLiftTranslation_change_base ideal_sq b c b

end SquareZeroTupleLiftTranslationTest
