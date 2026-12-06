/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.SquareZeroLiftMap
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.NormNum

/-! The projection of the split ideal `(ℚ[ε])² → ℚ[ε]` keeps one infinitesimal direction. -/

open Ideal Ideal.Quotient

namespace SquareZeroLiftMapTest

private abbrev Inner := DualNumber ℚ
private abbrev V := Inner × Inner
private abbrev Src := TrivSqZeroExt Inner V
private abbrev Tgt := TrivSqZeroExt Inner Inner

local instance : CommRing Inner := TrivSqZeroExt.commRing
local instance : CommRing Src := TrivSqZeroExt.commRing
local instance : CommRing Tgt := TrivSqZeroExt.commRing

private abbrev I : Ideal Src := TrivSqZeroExt.kerIdeal Inner V
private abbrev J : Ideal Tgt := TrivSqZeroExt.kerIdeal Inner Inner
private theorem hI : I ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq Inner V
private theorem hJ : J ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq Inner Inner

private abbrev first := LinearMap.fst Inner Inner Inner
private def dropSecond : Src →+* Tgt := (TrivSqZeroExt.map first).toRingHom

private theorem dropSecond_ideal : I ≤ J.comap dropSecond := by
  intro a ha
  change (dropSecond a).fst = 0
  exact (TrivSqZeroExt.fst_map first a).trans ha

private theorem dropSecond_inl (r : Inner) :
    dropSecond (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl r :=
  TrivSqZeroExt.map_inl first r

private theorem dropSecond_inr (w : V) :
    dropSecond (TrivSqZeroExt.inr w) = TrivSqZeroExt.inr w.1 :=
  TrivSqZeroExt.map_inr first w

private def eps : Inner := TrivSqZeroExt.inr 1
private theorem eps_sq : eps * eps = 0 := TrivSqZeroExt.inr_mul_inr ℚ _ _
private def srcBase : Src := TrivSqZeroExt.inl eps
private def tgtBase : Tgt := TrivSqZeroExt.inl eps
private theorem srcBase_sq : srcBase ^ 2 = 0 := by
  rw [pow_two, srcBase, TrivSqZeroExt.inl_mul_inl, eps_sq, TrivSqZeroExt.inl_zero]
private theorem tgtBase_sq : tgtBase ^ 2 = 0 := by
  rw [pow_two, tgtBase, TrivSqZeroExt.inl_mul_inl, eps_sq, TrivSqZeroExt.inl_zero]

private abbrev srcClass := mk I srcBase
private abbrev tgtClass := quotientMap J dropSecond dropSecond_ideal srcClass
private theorem tgtClass_eq : tgtClass = mk J tgtBase := by
  change quotientMap J dropSecond dropSecond_ideal (mk I srcBase) = mk J tgtBase
  rw [quotientMap_mk, srcBase, dropSecond_inl, tgtBase]

example : tgtClass ≠ 0 := by
  rw [tgtClass_eq]
  intro h
  have hm := (TrivSqZeroExt.mem_kerIdeal_iff_inr Inner Inner tgtBase).mp (eq_zero_iff_mem.mp h)
  exact one_ne_zero (congrArg (fun z : Tgt ↦ z.fst.snd) hm)

private def direction (w : V) : I :=
  ⟨TrivSqZeroExt.inr w, (TrivSqZeroExt.mem_kerIdeal_iff_inr Inner V _).mpr rfl⟩

private theorem srcDirection_mul (w : V) (hw : eps • w = 0) :
    (2 * srcBase) * (direction w : Src) = 0 := by
  change (2 * TrivSqZeroExt.inl eps) * TrivSqZeroExt.inr w = _
  rw [two_mul, add_mul, TrivSqZeroExt.inl_mul_inr, hw, TrivSqZeroExt.inr_zero, add_zero]

private theorem keep_smul : eps • ((eps, 0) : V) = 0 := by
  change (eps * eps, eps * 0) = ((0, 0) : V)
  rw [eps_sq, mul_zero]

private theorem lose_smul : eps • ((0, eps) : V) = 0 := by
  change (eps * 0, eps * eps) = ((0, 0) : V)
  rw [eps_sq, mul_zero]

private def b : SquareZeroLift I srcClass := ⟨srcBase, rfl, srcBase_sq⟩

private def srcLift (w : V) (hw : eps • w = 0) : SquareZeroLift I srcClass :=
  ⟨srcBase + (direction w : Src), by
    rw [map_add, eq_zero_iff_mem.mpr (direction w).property, add_zero], by
    rw [sq_add_of_mem_of_ideal_sq_eq_bot hI srcBase (direction w).property,
      srcBase_sq, srcDirection_mul w hw, add_zero]⟩

private def keptLift := srcLift (eps, 0) keep_smul
private def lostLift := srcLift (0, eps) lose_smul

private def tgtLift : SquareZeroLift J tgtClass := by
  have hmem : (TrivSqZeroExt.inr eps : Tgt) ∈ J :=
    (TrivSqZeroExt.mem_kerIdeal_iff_inr Inner Inner _).mpr rfl
  refine ⟨tgtBase + TrivSqZeroExt.inr eps, ?_, ?_⟩
  · rw [map_add, eq_zero_iff_mem.mpr hmem, add_zero, tgtClass_eq]
  · rw [sq_add_of_mem_of_ideal_sq_eq_bot hJ tgtBase hmem, tgtBase_sq, zero_add, two_mul, add_mul,
      tgtBase, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, eps_sq, TrivSqZeroExt.inr_zero, add_zero]

private def kept : squareZeroLiftDirections I b.val :=
  ⟨direction (eps, 0), (mem_squareZeroLiftDirections _).mpr (srcDirection_mul _ keep_smul)⟩

private def lost : squareZeroLiftDirections I b.val :=
  ⟨direction (0, eps), (mem_squareZeroLiftDirections _).mpr (srcDirection_mul _ lose_smul)⟩

example : lost ≠ 0 := by
  intro h
  have he := congrArg (fun t : squareZeroLiftDirections I b.val ↦ t.val.val.snd.2.snd) h
  exact one_ne_zero he

example : (squareZeroLiftDirectionMap dropSecond dropSecond_ideal b.val kept).val.val =
    (TrivSqZeroExt.inr eps : Tgt) := dropSecond_inr (eps, 0)

example : (squareZeroLiftDirectionMap dropSecond dropSecond_ideal b.val lost).val.val = 0 :=
  (dropSecond_inr (0, eps)).trans (TrivSqZeroExt.inr_zero Inner)

private theorem kept_to_target :
    squareZeroLiftMap dropSecond dropSecond_ideal keptLift = tgtLift := by
  apply Subtype.ext
  change dropSecond (srcBase + TrivSqZeroExt.inr (eps, 0)) = tgtBase + TrivSqZeroExt.inr eps
  rw [map_add, srcBase, dropSecond_inl, dropSecond_inr, tgtBase]

example : squareZeroLiftMap dropSecond dropSecond_ideal (squareZeroLiftTranslation hI b kept) =
    tgtLift := kept_to_target

example : squareZeroLiftTranslation hJ (squareZeroLiftMap dropSecond dropSecond_ideal b)
    (squareZeroLiftDirectionMap dropSecond dropSecond_ideal b.val kept) = tgtLift :=
  (squareZeroLiftMap_translation dropSecond dropSecond_ideal hI hJ b kept).symm.trans kept_to_target

example : ((squareZeroLiftTranslation hJ (squareZeroLiftMap dropSecond dropSecond_ideal b)).symm
    tgtLift).val.val.snd.snd = 1 := by
  rw [squareZeroLiftTranslation_symm_apply_val, squareZeroLiftMap_val]
  simp [tgtLift, b, srcBase, tgtBase, dropSecond_inl, eps]

example : (squareZeroLiftDirectionMap dropSecond dropSecond_ideal b.val
    ((squareZeroLiftTranslation hI b).symm keptLift)).val.val.snd.snd = 1 := by
  rw [squareZeroLiftDirectionMap_val, squareZeroLiftTranslation_symm_apply_val, map_sub]
  simp [keptLift, srcLift, direction, b, srcBase, dropSecond_inl, dropSecond_inr, eps]

example : (squareZeroLiftTranslation hJ (squareZeroLiftMap dropSecond dropSecond_ideal b)).symm
    tgtLift = squareZeroLiftDirectionMap dropSecond dropSecond_ideal b.val
      ((squareZeroLiftTranslation hI b).symm keptLift) := by
  rw [← kept_to_target]
  exact squareZeroLiftMap_translation_symm dropSecond dropSecond_ideal hI hJ b keptLift

example : ((squareZeroLiftTranslation hJ tgtLift).symm
    (squareZeroLiftMap dropSecond dropSecond_ideal lostLift)).val.val.snd.snd = -1 := by
  rw [squareZeroLiftMap_translation_change_base dropSecond dropSecond_ideal hI hJ b
    lostLift tgtLift]
  rw [squareZeroLiftDirectionMap_val, squareZeroLiftTranslation_symm_apply_val, map_sub]
  simp [lostLift, srcLift, direction, tgtLift, b, srcBase, tgtBase,
    dropSecond_inl, dropSecond_inr, eps]

/-- The image of the second-coordinate lift has coordinate `-1` at the target lift. -/
example : ((squareZeroLiftTranslation hJ tgtLift).symm
    (squareZeroLiftMap dropSecond dropSecond_ideal lostLift)).val.val.snd.snd = -1 := by
  simp only [squareZeroLiftTranslation_symm_apply_val, squareZeroLiftMap_val]
  simp [lostLift, srcLift, direction, tgtLift, srcBase, tgtBase,
    dropSecond_inl, dropSecond_inr, eps]

#print axioms Ideal.Quotient.squareZeroLiftMap_translation
#print axioms Ideal.Quotient.squareZeroLiftMap_translation_symm
#print axioms Ideal.Quotient.squareZeroLiftMap_translation_change_base

end SquareZeroLiftMapTest
