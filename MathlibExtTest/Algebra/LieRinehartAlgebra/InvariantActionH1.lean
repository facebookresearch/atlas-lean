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

section ProductCoefficients

private abbrev Coeff := ℚ × ℚ

@[simp] private lemma coeff_bracket_zero (x y : Coeff) : ⁅x, y⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, mul_comm x y, sub_self]

local instance : LieRinehartRing Coeff Coeff where
  lie_smul_eq_mul' := by intros; simp only [coeff_bracket_zero, mul_zero]
  leibniz_mul_right' := by intros; simp only [coeff_bracket_zero, smul_zero, zero_mul, add_zero]
  leibniz_smul_right' := by intros; simp only [coeff_bracket_zero, smul_zero, zero_smul, add_zero]

local instance : LieRinehartAlgebra ℚ Coeff Coeff where
  smul_lie := by intros; simp only [coeff_bracket_zero, smul_zero]
  lie_smul := by intros; simp only [coeff_bracket_zero, smul_zero]

private abbrev productComplex := lowDegreeShortComplex ℚ (A := Coeff) (L := Coeff)
private abbrev ProductH1 := lowDegreeH1 ℚ (A := Coeff) (L := Coeff)
private abbrev ProductInvariants := anchorInvariants ℚ (A := Coeff) (L := Coeff)

private def productMultiplier (a : Coeff) : ProductInvariants :=
  ⟨a, (mem_anchorInvariants ℚ (L := Coeff) a).2 fun x ↦ coeff_bracket_zero x a⟩

private lemma product_closed (α : OneCochain Coeff Coeff) : d₁₂ ℚ α = 0 := by
  apply twoCochain_ext
  intro x y
  simp only [d₁₂_apply, coeff_bracket_zero, map_zero, sub_zero, zero_apply]

private abbrev productForm (a : Coeff) : OneCochain Coeff Coeff := a • LinearMap.id

private def productCycle (a : Coeff) : productComplex.cycles :=
  productComplex.moduleCatCyclesIso.inv ⟨productForm a, LinearMap.mem_ker.mpr (product_closed _)⟩

private def productClass (a : Coeff) : ProductH1 := productComplex.homologyπ (productCycle a)

private lemma productClass_injective : Function.Injective productClass := by
  have hf : productComplex.f = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro x
    change d₀₁ ℚ a.down x = 0
    rw [d₀₁_apply, coeff_bracket_zero]
  have := ShortComplex.isIso_homologyπ productComplex hf
  intro a b h
  change productComplex.homologyπ (productCycle a) =
    productComplex.homologyπ (productCycle b) at h
  have hc := (ModuleCat.mono_iff_injective productComplex.homologyπ).1 inferInstance h
  have he := congrArg (fun z : productComplex.cycles ↦ productComplex.iCycles z) hc
  unfold productCycle at he
  rw [ShortComplex.moduleCatCyclesIso_inv_iCycles_apply,
    ShortComplex.moduleCatCyclesIso_inv_iCycles_apply] at he
  change productForm a = productForm b at he
  have hv := DFunLike.congr_fun he (1 : Coeff)
  change a * 1 = b * 1 at hv
  simpa only [mul_one] using hv

private abbrev nativeAction (a : ProductInvariants) :=
  ShortComplex.homologyMap (invariantMulShortComplex ℚ a)

private lemma native_product_value (a : ProductInvariants) (b : Coeff) :
    nativeAction a (productClass b) = productClass (a.val * b) := by
  rw [← invariantMulH1_apply]
  refine (invariantMulH1_class ℚ a (productForm b) (product_closed _)).trans ?_
  unfold productClass productCycle
  apply congrArg (fun z : productComplex.cycles ↦ productComplex.homologyπ z)
  apply congrArg (fun z : LinearMap.ker productComplex.g.hom ↦
    productComplex.moduleCatCyclesIso.inv z)
  exact Subtype.ext (mul_smul a.val b (LinearMap.id : OneCochain Coeff Coeff)).symm

private abbrev firstIdempotent : Coeff := (1, 0)

example : nativeAction (productMultiplier firstIdempotent) (productClass 1) =
    productClass firstIdempotent := by
  rw [native_product_value, mul_one]
  rfl

-- The invariant (1,0) is not a diagonal base scalar, even after acting on this class.
example (r : ℚ) : nativeAction (productMultiplier firstIdempotent) (productClass 1) ≠
    r • productClass 1 := by
  have hd : nativeAction (algebraMap ℚ ProductInvariants r) (productClass 1) =
      r • productClass 1 := by
    rw [← invariantMulH1_apply, AlgHom.commutes]
    rfl
  rw [← hd, native_product_value, native_product_value, mul_one, mul_one]
  intro h
  have he := productClass_injective h
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change (1 : ℚ) = r at h₁
  change (0 : ℚ) = r at h₂
  exact one_ne_zero (h₁.trans h₂.symm)

-- Both readings use the representative formula for the actual homology maps.
example :
    let a := productMultiplier (2, 3)
    let b := productMultiplier (5, 7)
    nativeAction a (nativeAction b (productClass 1)) = productClass (10, 21) ∧
      nativeAction (a * b) (productClass 1) = productClass (10, 21) := by
  dsimp only
  have weights : ((2, 3) : Coeff) * (5, 7) = (10, 21) := by
    apply Prod.ext <;> norm_num
  constructor
  · rw [native_product_value, native_product_value, mul_one]
    exact congrArg productClass weights
  · rw [native_product_value, mul_one]
    exact congrArg productClass weights

end ProductCoefficients
