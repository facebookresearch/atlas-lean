/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.LieRinehartAlgebra.H2EquivTransport

/-! Cyclic permutation of coordinate two-forms on an abelian Lie–Rinehart algebra. -/

open CategoryTheory LieRinehartCohomology

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev Space := ℚ × ℚ × ℚ

@[simp] private lemma spaceBracket (x y : Space) : ⁅x, y⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, mul_comm x y, sub_self]

local instance : LieRingModule Space ℚ where
  bracket _ _ := 0
  add_lie := by intros; simp
  lie_add := by intros; simp
  leibniz_lie := by intros; simp

@[simp] private lemma spaceAnchor (x : Space) (a : ℚ) : ⁅x, a⁆ = 0 := rfl

local instance : LieRinehartRing ℚ Space where
  lie_smul_eq_mul' := by intros; simp
  leibniz_mul_right' := by intros; simp
  leibniz_smul_right' := by intros; simp

local instance : LieRinehartAlgebra ℚ ℚ Space where
  smul_lie := by intros; simp
  lie_smul := by intros; simp

private def rotate : LieRinehartAlgebra.Equiv (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) Space Space where
  toLieEquiv :=
    { toFun := fun v ↦ (v.2.2, v.1, v.2.1)
      invFun := fun v ↦ (v.2.1, v.2.2, v.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := by intros; simp only [spaceBracket]; rfl }
  map_coeff_smul' := fun _ _ ↦ rfl
  map_anchor' := by intros; simp only [spaceAnchor, map_zero]

private abbrev coordX : OneCochain ℚ Space := LinearMap.fst ℚ ℚ (ℚ × ℚ)
private abbrev coordY : OneCochain ℚ Space :=
  (LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))
private abbrev coordZ : OneCochain ℚ Space :=
  (LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))

private abbrev areaXY : TwoCochain ℚ Space := wedge₁₁ coordX coordY
private abbrev areaYZ : TwoCochain ℚ Space := wedge₁₁ coordY coordZ
private abbrev ex : Space := (1, 0, 0)
private abbrev ey : Space := (0, 1, 0)
private abbrev ez : Space := (0, 0, 1)

private lemma closed (ω : TwoCochain ℚ Space) : d₂₃ ℚ ω = 0 := by
  apply threeCochain_ext
  intro x y z
  rw [d₂₃_apply, spaceBracket, spaceBracket, spaceBracket]
  have vanish (v : Space) : ω ![0, v] = 0 := by
    have he := ω.map_update_smul (![0, v] : Fin 2 → Space) 0 (0 : ℚ) v
    have ht (w : Space) : Function.update (![0, v] : Fin 2 → Space) 0 w = ![w, v] := by
      funext i
      fin_cases i <;> rfl
    simpa only [ht, zero_smul] using he
  simp only [spaceAnchor, vanish, sub_zero, add_zero, zero_apply]

private lemma coboundary_zero (α : OneCochain ℚ Space) : d₁₂ ℚ α = 0 := by
  apply twoCochain_ext
  intro x y
  simp only [d₁₂_apply, spaceAnchor, spaceBracket, map_zero, sub_zero, zero_apply]

private abbrev S := secondCochainShortComplex ℚ (A := ℚ) (L := Space)

private def classOf (ω : TwoCochain ℚ Space) : lowDegreeH2 ℚ (A := ℚ) (L := Space) :=
  S.homologyπ (ofClosedTwo ω (closed ω))

private lemma classOf_injective : Function.Injective classOf := by
  have hf : S.f = 0 := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun α ↦ coboundary_zero (show OneCochain ℚ Space from α))
  have := ShortComplex.isIso_homologyπ S hf
  intro ω η h
  change S.homologyπ (ofClosedTwo ω (closed ω)) = S.homologyπ (ofClosedTwo η (closed η)) at h
  have hcycle := (ModuleCat.mono_iff_injective S.homologyπ).1 inferInstance h
  have hv := congrArg (fun z : S.cycles ↦ S.iCycles z) hcycle
  rw [iCycles_ofClosedTwo, iCycles_ofClosedTwo] at hv
  exact hv

private lemma xy_value : areaXY ![ex, ey] = 1 := by simp
private lemma yz_value : areaYZ ![ey, ez] = 1 := by simp
private lemma yz_value_xy : areaYZ ![ex, ey] = 0 := by simp

example : classOf areaXY ≠ 0 ∧ classOf areaYZ ≠ 0 ∧ classOf areaXY ≠ classOf areaYZ := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨α, hα⟩ := (h2Class_eq_zero_iff areaXY (closed _)).1 h
    rw [coboundary_zero] at hα
    have hv := DFunLike.congr_fun hα (![ex, ey] : Fin 2 → Space)
    rw [zero_apply, xy_value] at hv
    exact zero_ne_one hv
  · intro h
    obtain ⟨α, hα⟩ := (h2Class_eq_zero_iff areaYZ (closed _)).1 h
    rw [coboundary_zero] at hα
    have hv := DFunLike.congr_fun hα (![ey, ez] : Fin 2 → Space)
    rw [zero_apply, yz_value] at hv
    exact zero_ne_one hv
  · intro h
    have hv := DFunLike.congr_fun (classOf_injective h) (![ex, ey] : Fin 2 → Space)
    rw [xy_value, yz_value_xy] at hv
    exact one_ne_zero hv

example : rotate.h2LinearEquiv (classOf areaXY) = classOf areaYZ := by
  change rotate.h2LinearEquiv (h2Class areaXY (closed _)) = h2Class areaYZ (closed _)
  rw [rotate.h2LinearEquiv_h2Class]
  congr 1
  apply twoCochain_ext
  intro x y
  obtain ⟨u, rfl⟩ := rotate.toLieEquiv.surjective x
  obtain ⟨v, rfl⟩ := rotate.toLieEquiv.surjective y
  change rotate.twoCochainLinearEquiv areaXY ![rotate u, rotate v] = areaYZ ![rotate u, rotate v]
  rw [rotate.twoCochainLinearEquiv_apply, rotate.inverse_apply_apply, rotate.inverse_apply_apply,
    wedge₁₁_apply, wedge₁₁_apply]
  rfl

example : rotate.h2LinearEquiv.symm (classOf areaYZ) = classOf areaXY := by
  change rotate.h2LinearEquiv.symm (h2Class areaYZ (closed _)) = h2Class areaXY (closed _)
  rw [rotate.h2LinearEquiv_symm_h2Class]
  congr 1
  apply twoCochain_ext
  intro x y
  rw [rotate.twoCochainLinearEquiv_symm_apply, wedge₁₁_apply, wedge₁₁_apply]
  rfl
