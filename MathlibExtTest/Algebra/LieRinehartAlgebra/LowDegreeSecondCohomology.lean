/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.LieRinehartAlgebra.LowDegreeSecondCohomology
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Nonexact abelian and exact polynomial two-forms in second cohomology. -/

open CategoryTheory LieRinehartCohomology
open scoped LieRing

noncomputable section

section Abelian

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev Plane := ℚ × ℚ

@[simp] private lemma planeBracket (x y : Plane) : ⁅x, y⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, mul_comm x y, sub_self]

local instance : LieRingModule Plane ℚ where
  bracket _ _ := 0
  add_lie := by intros; simp
  lie_add := by intros; simp
  leibniz_lie := by intros; simp

@[simp] private lemma planeAnchor (x : Plane) (a : ℚ) : ⁅x, a⁆ = 0 := rfl

local instance : LieRinehartRing ℚ Plane where
  lie_smul_eq_mul' := by intros; simp
  leibniz_mul_right' := by intros; simp
  leibniz_smul_right' := by intros; simp

local instance : LieRinehartAlgebra ℚ ℚ Plane where
  smul_lie := by intros; simp
  lie_smul := by intros; simp

private abbrev area : TwoCochain ℚ Plane := wedge₁₁ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)
private abbrev ex : Plane := (1, 0)
private abbrev ey : Plane := (0, 1)

private lemma area_value : area ![ex, ey] = 1 := by simp

private lemma area_closed : d₂₃ ℚ area = 0 := by
  apply threeCochain_ext
  intro x y z
  simp only [d₂₃_apply, planeBracket, planeAnchor, wedge₁₁_apply, map_zero, zero_mul, mul_zero,
    sub_zero, add_zero, zero_apply]

-- The two coordinate directions give area one, whereas every coboundary gives zero.
example : h2Class area area_closed ≠ 0 := by
  intro h
  obtain ⟨α, hα⟩ := (h2Class_eq_zero_iff area area_closed).1 h
  have he := DFunLike.congr_fun hα (![ex, ey] : Fin 2 → Plane)
  rw [area_value, d₁₂_apply, planeAnchor, planeAnchor, planeBracket, map_zero,
    sub_zero, sub_zero] at he
  exact zero_ne_one he

example : (show TwoCochain ℚ Plane from
    (secondCochainShortComplex ℚ (A := ℚ) (L := Plane)).iCycles
      (ofClosedTwo area area_closed)) ![ex, ey] = 1 := by
  exact (congrArg (fun ω : TwoCochain ℚ Plane ↦ ω ![ex, ey])
    (iCycles_ofClosedTwo area area_closed)).trans area_value

private abbrev planeComplex := secondCochainShortComplex ℚ (A := ℚ) (L := Plane)

private lemma plane_d₁₂_zero : planeComplex.f = 0 := by
  have h : ∀ α : OneCochain ℚ Plane, d₁₂ ℚ α = 0 := by
    intro α
    apply twoCochain_ext
    intro x y
    simp only [d₁₂_apply, planeAnchor, planeBracket, map_zero, sub_zero, zero_apply]
  apply ModuleCat.hom_ext
  exact LinearMap.ext (fun α ↦ h (show OneCochain ℚ Plane from α))

private lemma twice_area_closed : d₂₃ ℚ ((2 : ℚ) • area) = 0 := by
  rw [map_smul, area_closed, smul_zero]

private def coordinateValue (z : planeComplex.cycles) : ℚ :=
  (show TwoCochain ℚ Plane from planeComplex.iCycles z) ![ex, ey]

-- With no boundaries, the homology projection keeps the two cycle values distinct.
example :
    let z₁ := ofClosedTwo area area_closed
    let z₂ := ofClosedTwo ((2 : ℚ) • area) twice_area_closed
    coordinateValue z₁ = 1 ∧ coordinateValue z₂ = 2 ∧
      planeComplex.homologyπ z₁ ≠ 0 ∧ planeComplex.homologyπ z₂ ≠ 0 ∧
      planeComplex.homologyπ z₁ ≠ planeComplex.homologyπ z₂ := by
  dsimp only
  have h₀ : coordinateValue 0 = 0 := by
    unfold coordinateValue
    rw [map_zero]
    rfl
  have h₁ : coordinateValue (ofClosedTwo area area_closed) = 1 :=
    (congrArg (fun ω : TwoCochain ℚ Plane ↦ ω ![ex, ey])
      (iCycles_ofClosedTwo area area_closed)).trans area_value
  have h₂ : coordinateValue (ofClosedTwo ((2 : ℚ) • area) twice_area_closed) = 2 := by
    calc
      _ = ((2 : ℚ) • area) ![ex, ey] :=
        congrArg (fun ω : TwoCochain ℚ Plane ↦ ω ![ex, ey]) (iCycles_ofClosedTwo _ _)
      _ = _ := by rw [smul_apply, area_value, smul_eq_mul, mul_one]
  have := ShortComplex.isIso_homologyπ planeComplex plane_d₁₂_zero
  have injectiveπ := (ModuleCat.mono_iff_injective planeComplex.homologyπ).1 inferInstance
  refine ⟨h₁, h₂, ?_, ?_, ?_⟩
  · intro h
    have hv := congrArg coordinateValue (injectiveπ (h.trans (map_zero _).symm))
    rw [h₁, h₀] at hv
    exact one_ne_zero hv
  · intro h
    have hv := congrArg coordinateValue (injectiveπ (h.trans (map_zero _).symm))
    rw [h₂, h₀] at hv
    norm_num at hv
  · intro h
    have hv := congrArg coordinateValue (injectiveπ h)
    rw [h₁, h₂] at hv
    norm_num at hv

end Abelian

section Polynomial

open MvPolynomial

private abbrev P := MvPolynomial (Fin 3) ℚ
private abbrev Der := Derivation ℚ P P
private def dx : Der := pderiv 0
private def dy : Der := pderiv 1

private def dY : OneCochain P Der where
  toFun D := D (X 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private lemma dY_apply (D : Der) : dY D = D (X 1) := rfl

private abbrev weighted : OneCochain P Der := (X 0 : P) • dY
private abbrev boundary : TwoCochain P Der := d₁₂ ℚ weighted

private lemma bracket_dx_dy : ⁅dx, dy⁆ = 0 := by
  apply Derivation.ext
  intro p
  change pderiv 0 (pderiv 1 p) - pderiv 1 (pderiv 0 p) = 0
  exact sub_eq_zero.mpr (pderiv_comm 0 1 p)

private lemma boundary_value : boundary ![dx, dy] = 1 := by
  rw [d₁₂_apply, bracket_dx_dy]
  simp [weighted, dx, dy]

private lemma boundary_closed : d₂₃ ℚ boundary = 0 :=
  DFunLike.congr_fun (d₂₃_comp_d₁₂ ℚ (A := P) (L := Der)) weighted

-- The nonzero polynomial coboundary is closed and has zero cohomology class.
example : (show TwoCochain P Der from
    (secondCochainShortComplex ℚ (A := P) (L := Der)).f weighted) ![dx, dy] = 1 ∧
    (secondCochainShortComplex ℚ (A := P) (L := Der)).g boundary = 0 ∧
    h2Class boundary boundary_closed = 0 := by
  refine ⟨?_, ?_, (h2Class_eq_zero_iff boundary boundary_closed).2 ⟨weighted, rfl⟩⟩
  · exact (congrArg (fun ω : TwoCochain P Der ↦ ω ![dx, dy])
      (secondCochainShortComplex_f ℚ weighted)).trans boundary_value
  · exact (secondCochainShortComplex_g ℚ boundary).trans boundary_closed

end Polynomial
