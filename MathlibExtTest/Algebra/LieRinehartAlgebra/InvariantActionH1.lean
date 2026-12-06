/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.LieRinehartAlgebra.InvariantActionH1

/-! Distinct invariant multipliers on a nonzero native first cohomology class. -/

open CategoryTheory LieRinehartCohomology

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

@[simp] private lemma bracket_zero (x y : ℚ) : ⁅x, y⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, mul_comm x y, sub_self]

local instance : LieRinehartRing ℚ ℚ where
  lie_smul_eq_mul' := by intros; simp
  leibniz_mul_right' := by intros; simp
  leibniz_smul_right' := by intros; simp

local instance : LieRinehartAlgebra ℚ ℚ ℚ where

private abbrev S := lowDegreeShortComplex ℚ (A := ℚ) (L := ℚ)
private abbrev H := lowDegreeH1 ℚ (A := ℚ) (L := ℚ)
private abbrev Invariants := anchorInvariants ℚ (A := ℚ) (L := ℚ)

private def multiplier (a : ℚ) : Invariants :=
  ⟨a, (mem_anchorInvariants ℚ (L := ℚ) a).2 fun x ↦ bracket_zero x a⟩

private lemma incoming_zero : S.f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro x
  change d₀₁ ℚ a.down x = 0
  simp

private lemma closed (α : OneCochain ℚ ℚ) : d₁₂ ℚ α = 0 := by
  apply twoCochain_ext
  intro x y
  simp

private abbrev form (a : ℚ) : OneCochain ℚ ℚ := a • LinearMap.id

private def cycleOf (a : ℚ) : S.cycles :=
  S.moduleCatCyclesIso.inv ⟨form a, LinearMap.mem_ker.mpr (closed _)⟩

private def classOf (a : ℚ) : H := S.homologyπ (cycleOf a)

private lemma classOf_injective : Function.Injective classOf := by
  have := ShortComplex.isIso_homologyπ S incoming_zero
  intro a b h
  change S.homologyπ (cycleOf a) = S.homologyπ (cycleOf b) at h
  have hc := (ModuleCat.mono_iff_injective S.homologyπ).1 inferInstance h
  have he := congrArg (fun z : S.cycles ↦ S.iCycles z) hc
  unfold cycleOf at he
  rw [ShortComplex.moduleCatCyclesIso_inv_iCycles_apply,
    ShortComplex.moduleCatCyclesIso_inv_iCycles_apply] at he
  change form a = form b at he
  simpa using DFunLike.congr_fun he (1 : ℚ)

private lemma classOf_zero : classOf 0 = 0 := by
  unfold classOf cycleOf
  have hz : (⟨form 0, LinearMap.mem_ker.mpr (closed _)⟩ : LinearMap.ker S.g.hom) = 0 := by
    apply Subtype.ext
    change form 0 = 0
    exact zero_smul ℚ LinearMap.id
  rw [hz, map_zero, map_zero]

example : classOf 1 ≠ 0 := by
  intro h
  exact one_ne_zero (classOf_injective (h.trans classOf_zero.symm))

private lemma native_map_value (a : ℚ) :
    ShortComplex.homologyMap (invariantMulShortComplex ℚ (multiplier a)) (classOf 1) =
      classOf a := by
  rw [← invariantMulH1_apply]
  have h := invariantMulH1_class ℚ (multiplier a) (LinearMap.id : OneCochain ℚ ℚ) (closed _)
  simp only [classOf, cycleOf, form, one_smul]
  exact h

example :
    ShortComplex.homologyMap (invariantMulShortComplex ℚ (multiplier 2)) (classOf 1) = classOf 2 ∧
      ShortComplex.homologyMap (invariantMulShortComplex ℚ (multiplier 3)) (classOf 1) = classOf 3 ∧
      ShortComplex.homologyMap (invariantMulShortComplex ℚ (multiplier 2)) (classOf 1) ≠
        ShortComplex.homologyMap (invariantMulShortComplex ℚ (multiplier 3)) (classOf 1) := by
  refine ⟨native_map_value _, native_map_value _, ?_⟩
  rw [native_map_value, native_map_value]
  intro h
  have he := classOf_injective h
  norm_num at he
