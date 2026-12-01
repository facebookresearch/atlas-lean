/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Probability.PointProcess.BinaryCylinderLaw

/-! # Tests for binary cylinder laws -/

open BinaryCylinderLaw MeasureTheory
open scoped BigOperators ComplexOrder

private noncomputable def pointLaw {I : Type*} (x : I → Bool) : BinaryCylinderLaw I :=
  (Measure.dirac x).toProbabilityMeasure

open scoped Classical in
private theorem pointLaw_singleton {F : Type*} [Fintype F] (x y : F → Bool) :
    (pointLaw x : Measure (F → Bool)) {y} = if x = y then 1 else 0 := by
  rw [pointLaw, Measure.coe_toProbabilityMeasure,
    Measure.dirac_apply' _ (measurableSet_singleton y)]
  by_cases h : x = y <;> simp [h]

private def mixed (i : Fin 2) : Bool := decide (i = 0)

private theorem mixed_generatingPolynomial :
    (pointLaw mixed).generatingPolynomial = MvPolynomial.X (0 : Fin 2) := by
  classical
  rw [generatingPolynomial, Finset.sum_eq_single mixed]
  · simp [pointLaw_singleton, mixed]
  · intro x _ hx
    simp [pointLaw_singleton, Ne.symm hx]
  · simp

-- The vacant site contributes neither a variable nor a zero factor.
example (z : Fin 2 → ℂ) : MvPolynomial.eval z (pointLaw mixed).generatingPolynomial = z 0 := by
  rw [mixed_generatingPolynomial, MvPolynomial.eval_X]

example : (pointLaw mixed).StronglyRayleighFinite := by
  change (pointLaw mixed).generatingPolynomial.IsRealStable
  refine ⟨map_star_generatingPolynomial _, ?_⟩
  intro z hz
  rw [mixed_generatingPolynomial, MvPolynomial.eval_X]
  intro h
  have hi := hz 0
  simp [h] at hi

private def twoSites : Finset (Fin 2) := Finset.univ

private def mixedOnTwo (i : twoSites) : Bool := mixed i.1

example : ((pointLaw mixed).marginal twoSites : Measure (twoSites → Bool)) {mixedOnTwo} = 1 := by
  rw [marginal_apply_singleton]
  change Measure.dirac mixed (cylinder twoSites mixedOnTwo) = 1
  exact Measure.dirac_apply_of_mem (Set.mem_singleton_iff.mpr rfl)

-- A true value at the vacant site must be excluded by an exact cylinder.
example : (fun _ : Fin 2 ↦ true) ∉ cylinder twoSites mixedOnTwo := by
  intro h
  change twoSites.restrict (fun _ ↦ true) ∈ ({mixedOnTwo} : Set (twoSites → Bool)) at h
  have hi := congrFun (Set.mem_singleton_iff.mp h) (⟨1, Finset.mem_univ _⟩ : twoSites)
  change true = mixed 1 at hi
  simp [mixed] at hi

-- The empty cylinder and the empty principal determinant both give one.
example (μ : BinaryCylinderLaw (Fin 2)) (K : Fin 2 → Fin 2 → ℂ) :
    (((μ : Measure (Fin 2 → Bool)) (cylinder ∅ (fun _ ↦ true))).toReal : ℂ) =
      (principalCompression K ∅).det := by
  have hEmpty (i : (∅ : Finset (Fin 2))) : False := Finset.notMem_empty i.val i.property
  let : IsEmpty (∅ : Finset (Fin 2)) := ⟨hEmpty⟩
  have hc : cylinder (∅ : Finset (Fin 2)) (fun _ ↦ true) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    exact Set.mem_singleton_iff.mpr (funext fun i ↦ (hEmpty i).elim)
  simp [hc, Matrix.det_isEmpty]

private def twoSitesEquiv : Fin 2 ≃ twoSites where
  toFun i := ⟨i, Finset.mem_univ i⟩
  invFun i := i.1
  left_inv _ := rfl
  right_inv _ := rfl

private def offDiagonal (i j : Fin 2) : ℂ := if i = j then 0 else 1

-- Ignoring either off-diagonal entry changes this determinant from −1 to 0.
example : (principalCompression offDiagonal twoSites).det = -1 := by
  rw [← Matrix.det_submatrix_equiv_self twoSitesEquiv, Matrix.det_fin_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp [Matrix.submatrix_apply, principalCompression, twoSitesEquiv, offDiagonal, h01, Ne.symm h01]

-- Positivity of the kernel alone does not suffice: the complement has a negative diagonal.
example : ¬ PositiveContractionMatrix ((1 : Matrix (Fin 1) (Fin 1) ℂ) + 1) := by
  intro h
  have hm := h.2.diag_nonneg (i := (0 : Fin 1))
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq] at hm
  have hr := (Complex.nonneg_iff.mp hm).1
  norm_num [Complex.sub_re, Complex.add_re] at hr

example (s : Finset (Fin 2)) :
    (iidUnitLabels (Fin 2) : Measure (Fin 2 → UnitLabel)).map s.restrict =
      Measure.pi (fun _ : s ↦ (volume : Measure UnitLabel)) := by
  exact Measure.infinitePi_map_restrict (fun _ : Fin 2 ↦ (volume : Measure UnitLabel)) (I := s)

private theorem map_constant {I : Type*} (x : I → Bool) :
    Measure.map (fun _ : I → UnitLabel ↦ x) (iidUnitLabels I : Measure (I → UnitLabel)) =
      (pointLaw x : Measure (I → Bool)) := by
  classical
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_const hs, pointLaw, Measure.coe_toProbabilityMeasure,
    Measure.dirac_apply' _ hs]
  have hp : (fun _ : I → UnitLabel ↦ x) ⁻¹' s = if x ∈ s then Set.univ else ∅ := by
    ext u
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hp]
  by_cases hx : x ∈ s <;> simp [hx]

section Group

variable {Γ : Type*} [Group Γ]

example : HasEquivariantIIDFactor (pointLaw (fun _ : Γ ↦ false)) :=
  ⟨fun _ _ ↦ false, ⟨measurable_const, fun _ _ ↦ rfl, map_constant _⟩⟩

private noncomputable def markIdentity (h : Γ) : Bool := by
  classical
  exact decide (h = 1)

-- This map has the stated pushforward but does not commute with a nonidentity shift.
example (g : Γ) (hg : g ≠ 1) :
    let x : Γ → Bool := markIdentity
    let φ : (Γ → UnitLabel) → (Γ → Bool) := fun _ ↦ x
    Measure.map φ (iidUnitLabels Γ : Measure (Γ → UnitLabel)) = (pointLaw x : Measure (Γ → Bool)) ∧
      ¬ IsEquivariantIIDFactor (pointLaw x) φ := by
  refine ⟨map_constant _, fun h ↦ ?_⟩
  have hi := congrFun (h.equivariant g (fun _ ↦ ⟨0, by simp⟩)) g
  change markIdentity g = markIdentity (g⁻¹ * g) at hi
  simp [markIdentity, hg] at hi

end Group
