/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.LieRinehartAlgebra.H2EquivTransportCoherence

/-! Noncommuting coordinate permutations on second cohomology. -/

open CategoryTheory LieRinehartCohomology LieRinehartAlgebra.Equiv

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

private def asLie (e : Space ≃ₗ[ℚ] Space) : Space ≃ₗ⁅ℚ⁆ Space where
  __ := e
  map_lie' := by
    intros
    simp only [spaceBracket]
    exact e.map_zero

private def compatible (e : Space ≃ₗ⁅ℚ⁆ Space) :
    LieRinehartAlgebra.Equiv (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) Space Space where
  toLieEquiv := e
  map_coeff_smul' a x := e.toLinearEquiv.map_smul a x
  map_anchor' := by intros; simp only [spaceAnchor, map_zero]

private def swapXY : Space ≃ₗ⁅ℚ⁆ Space := asLie
  { toFun := fun v ↦ (v.2.1, v.1, v.2.2)
    invFun := fun v ↦ (v.2.1, v.1, v.2.2)
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private def swapYZ : Space ≃ₗ⁅ℚ⁆ Space := asLie
  { toFun := fun v ↦ (v.1, v.2.2, v.2.1)
    invFun := fun v ↦ (v.1, v.2.2, v.2.1)
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private abbrev xy := compatible swapXY
private abbrev yz := compatible swapYZ

private abbrev coordX : OneCochain ℚ Space := LinearMap.fst ℚ ℚ (ℚ × ℚ)
private abbrev coordY : OneCochain ℚ Space :=
  (LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))
private abbrev coordZ : OneCochain ℚ Space :=
  (LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))

private abbrev areaXY : TwoCochain ℚ Space := wedge₁₁ coordX coordY
private abbrev areaXZ : TwoCochain ℚ Space := wedge₁₁ coordX coordZ
private abbrev areaYZ : TwoCochain ℚ Space := wedge₁₁ coordY coordZ
private abbrev ex : Space := (1, 0, 0)
private abbrev ey : Space := (0, 1, 0)
private abbrev ez : Space := (0, 0, 1)

private lemma closed (ω : TwoCochain ℚ Space) : d₂₃ ℚ ω = 0 := by
  have vanish (v : Space) : ω ![0, v] = 0 := by
    have ht (w : Space) : Function.update (![0, v] : Fin 2 → Space) 0 w = ![w, v] := by
      funext i
      fin_cases i <;> rfl
    simpa only [ht, zero_smul] using ω.map_update_smul ![0, v] 0 (0 : ℚ) v
  apply threeCochain_ext
  intro x y z
  simp only [d₂₃_apply, spaceBracket, spaceAnchor, vanish, sub_zero, add_zero, zero_apply]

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

private lemma xy_nonzero : classOf areaXY ≠ 0 := by
  intro h
  obtain ⟨α, hα⟩ := (h2Class_eq_zero_iff areaXY (closed _)).1 h
  have hv := DFunLike.congr_fun (hα.symm.trans (coboundary_zero α)) (![ex, ey] : Fin 2 → Space)
  norm_num at hv

private def xyThenYz := compatible (swapXY.trans swapYZ)
private def yzThenXy := compatible (swapYZ.trans swapXY)

private lemma forward_class : xyThenYz.h2LinearEquiv (classOf areaXY) = classOf (-areaXZ) := by
  change xyThenYz.h2LinearEquiv (h2Class areaXY (closed _)) = h2Class (-areaXZ) (closed _)
  rw [h2LinearEquiv_h2Class]
  congr 1
  apply twoCochain_ext
  intro x y
  obtain ⟨u, rfl⟩ := xyThenYz.toLieEquiv.surjective x
  obtain ⟨v, rfl⟩ := xyThenYz.toLieEquiv.surjective y
  change xyThenYz.twoCochainLinearEquiv areaXY ![xyThenYz u, xyThenYz v] = _
  rw [twoCochainLinearEquiv_apply, xyThenYz.inverse_apply_apply, xyThenYz.inverse_apply_apply,
    neg_apply, wedge₁₁_apply, wedge₁₁_apply]
  change u.1 * v.2.1 - v.1 * u.2.1 = -(u.2.1 * v.1 - v.2.1 * u.1)
  ring

private lemma reverse_class : yzThenXy.h2LinearEquiv (classOf areaXY) = classOf areaYZ := by
  change yzThenXy.h2LinearEquiv (h2Class areaXY (closed _)) = h2Class areaYZ (closed _)
  rw [h2LinearEquiv_h2Class]
  congr 1
  apply twoCochain_ext
  intro x y
  obtain ⟨u, rfl⟩ := yzThenXy.toLieEquiv.surjective x
  obtain ⟨v, rfl⟩ := yzThenXy.toLieEquiv.surjective y
  change yzThenXy.twoCochainLinearEquiv areaXY ![yzThenXy u, yzThenXy v] = _
  rw [twoCochainLinearEquiv_apply, yzThenXy.inverse_apply_apply, yzThenXy.inverse_apply_apply,
    wedge₁₁_apply, wedge₁₁_apply]
  rfl

-- The order of the two swaps is detectable on homology, not just on representatives.
example : yz.h2LinearEquiv (xy.h2LinearEquiv (classOf areaXY)) ≠
    xy.h2LinearEquiv (yz.h2LinearEquiv (classOf areaXY)) := by
  have hF : xyThenYz.h2LinearEquiv = xy.h2LinearEquiv.trans yz.h2LinearEquiv :=
    h2LinearEquiv_eq_trans xy yz xyThenYz rfl
  have hG : yzThenXy.h2LinearEquiv = yz.h2LinearEquiv.trans xy.h2LinearEquiv :=
    h2LinearEquiv_eq_trans yz xy yzThenXy rfl
  rw [← LinearEquiv.trans_apply, ← hF, ← LinearEquiv.trans_apply, ← hG,
    forward_class, reverse_class]
  intro h
  have hv := DFunLike.congr_fun (classOf_injective h) (![ex, ez] : Fin 2 → Space)
  norm_num at hv

example :
    xyThenYz.h2LinearEquiv (classOf areaXY) ≠ 0 ∧ yzThenXy.h2LinearEquiv (classOf areaXY) ≠ 0 := by
  exact ⟨fun h ↦ xy_nonzero (xyThenYz.h2LinearEquiv.injective (h.trans (map_zero _).symm)),
    fun h ↦ xy_nonzero (yzThenXy.h2LinearEquiv.injective (h.trans (map_zero _).symm))⟩

example : (compatible LieEquiv.refl).h2LinearEquiv (classOf areaXY) = classOf areaXY := by
  rw [h2LinearEquiv_eq_refl (compatible LieEquiv.refl) rfl, LinearEquiv.refl_apply]

example : xyThenYz.inverse.h2LinearEquiv (classOf (-areaXZ)) = classOf areaXY := by
  rw [h2LinearEquiv_inverse, ← forward_class, LinearEquiv.symm_apply_apply]
