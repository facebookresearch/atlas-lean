/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.BeltramiRetinotopicSmoothing
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Complex RetinotopicSmoothing

noncomputable section

private def corners : Fin 3 → ℂ := ![0, 1, I]

private def triangle : Mesh (Fin 3) Unit where
  u := corners
  corner _ := id
  positive _ := by norm_num [det_edgeFrame, corners, Function.comp_def]

-- The finite supremum accepts the reference triangle and rejects a fold or a collapse.
example : triangle.Admissible corners := by
  rw [triangle.admissible_iff]
  exact triangle.positive

example : ¬ triangle.Admissible ![0, I, 1] := by
  intro h
  have ht := (triangle.admissible_iff _).1 h ()
  norm_num [det_edgeFrame, triangle, Function.comp_def] at ht

example : ¬ triangle.Admissible ![0, 1, 2] := by
  intro h
  have ht := (triangle.admissible_iff _).1 h ()
  norm_num [det_edgeFrame, triangle, Function.comp_def] at ht

-- The published strict projection trigger fixes the unit circle, not just its interior.
example (ε : {r : ℝ // 0 < r}) : chopped ε I = I := by simp [chopped]

-- Zero confidence does not remove the smoothness cost. A constant fit still has zero energy,
-- but it is inadmissible because its target face collapses.
example (z : ℂ) (s : {r : ℝ // 0 < r}) :
    triangle.energy (fun _ => z) (fun _ => 0) s (fun _ => z) = 0 := by
  simp [Mesh.energy, Mesh.faceDifferential, edgeFrame]

-- Subdivide the unit square along the diagonal 0 to 1+i. Both faces use the same four vertices.
open MeasureTheory Set
open scoped ENNReal NNReal

private def squarePoints : Fin 4 → ℂ := ![0, 1, 1 + I, I]

private def squareCorners : Bool → Fin 3 → Fin 4
  | false => ![0, 1, 2]
  | true => ![0, 2, 3]

private def square : Mesh (Fin 4) Bool where
  u := squarePoints
  corner := squareCorners
  positive t := by cases t <;> norm_num [det_edgeFrame, squarePoints, squareCorners]

private def orderedCoords (x y : ℂ →ₗ[ℝ] ℝ) : Set ℂ :=
  {z | 0 ≤ y z ∧ y z ≤ x z ∧ x z ≤ 1}

private theorem orderedCoords_convex (x y : ℂ →ₗ[ℝ] ℝ) : Convex ℝ (orderedCoords x y) := by
  intro z hz q hq a b ha hb hab
  obtain ⟨hz₀, hzy, hz₁⟩ := hz
  obtain ⟨hq₀, hqy, hq₁⟩ := hq
  simp only [orderedCoords, Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hz₀) (mul_nonneg hb hq₀),
    add_le_add (mul_le_mul_of_nonneg_left hzy ha) (mul_le_mul_of_nonneg_left hqy hb), ?_⟩
  simpa [hab] using add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hq₁ hb)

private theorem three_mem (p : Fin 3 → ℂ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) : a • p 0 + b • p 1 + c • p 2 ∈ convexHull ℝ (range p) := by
  let w : Fin 3 → ℝ := ![a, b, c]
  have hpos (i : Fin 3) (_ : i ∈ Finset.univ) : 0 ≤ w i := by
    fin_cases i <;> assumption
  have hsum : ∑ i, w i = 1 := by simpa [Fin.sum_univ_succ, w, add_assoc] using hs
  have h := (convex_convexHull ℝ (range p)).sum_mem hpos hsum
    (fun i _ => subset_convexHull ℝ _ (mem_range_self i))
  simpa [Fin.sum_univ_succ, w, add_assoc] using h

private theorem lower_face : square.face false = orderedCoords reLm imLm := by
  apply Subset.antisymm
  · apply convexHull_min _ (orderedCoords_convex _ _)
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> norm_num [orderedCoords, square, squarePoints, squareCorners]
  · rintro z ⟨hy, hyx, hx⟩
    let p := square.u ∘ square.corner false
    have hm := three_mem p (1 - z.re) (z.re - z.im) z.im (sub_nonneg.mpr hx)
      (sub_nonneg.mpr hyx) hy (by ring)
    have he : (1 - z.re) • p 0 + (z.re - z.im) • p 1 + z.im • p 2 = z := by
      apply Complex.ext <;>
        simp [p, square, squarePoints, squareCorners, Complex.real_smul]
    exact he ▸ hm

private theorem upper_face : square.face true = orderedCoords imLm reLm := by
  apply Subset.antisymm
  · apply convexHull_min _ (orderedCoords_convex _ _)
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> norm_num [orderedCoords, square, squarePoints, squareCorners]
  · rintro z ⟨hx, hxy, hy⟩
    let p := square.u ∘ square.corner true
    have hm := three_mem p (1 - z.im) z.re (z.im - z.re) (sub_nonneg.mpr hy)
      hx (sub_nonneg.mpr hxy) (by ring)
    have he : (1 - z.im) • p 0 + z.re • p 1 + (z.im - z.re) • p 2 = z := by
      apply Complex.ext <;>
        simp [p, square, squarePoints, squareCorners, Complex.real_smul]
    exact he ▸ hm

private def squarePatch : Set ℂ :=
  measurableEquivRealProd ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

private theorem square_cover : squarePatch = ⋃ t, square.face t := by
  ext z
  change (z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1) ↔ _
  have hu : (z ∈ ⋃ t, square.face t) ↔ z ∈ square.face false ∨ z ∈ square.face true := by
    rw [mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      cases t with
      | false => exact Or.inl ht
      | true => exact Or.inr ht
    · rintro (hl | hr)
      · exact ⟨false, hl⟩
      · exact ⟨true, hr⟩
  rw [hu, lower_face, upper_face]
  change ((_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _)) ↔
    (0 ≤ z.im ∧ z.im ≤ z.re ∧ z.re ≤ 1) ∨ (0 ≤ z.re ∧ z.re ≤ z.im ∧ z.im ≤ 1)
  constructor
  · rintro ⟨hx, hy⟩
    exact (le_total z.im z.re).imp (fun h => ⟨hy.1, h, hx.2⟩) (fun h => ⟨hx.1, h, hy.2⟩)
  · rintro (⟨hy, h, hx⟩ | ⟨hx, h, hy⟩)
    · exact ⟨⟨hy.trans h, hx⟩, ⟨hy, h.trans hx⟩⟩
    · exact ⟨⟨hx, h.trans hy⟩, ⟨hx.trans h, hy⟩⟩

private theorem square_disjoint : Pairwise fun i j =>
    AEDisjoint volume (square.face i) (square.face j) := by
  let k := LinearMap.ker (reLm - imLm)
  have hk : k ≠ ⊤ := by
    intro h
    have h1 : (1 : ℂ) ∈ k := h ▸ Submodule.mem_top
    norm_num [k, LinearMap.mem_ker] at h1
  have h : AEDisjoint volume (square.face false) (square.face true) := by
    apply measure_mono_null _ (Measure.addHaar_submodule volume k hk)
    rw [lower_face, upper_face]
    rintro z ⟨⟨_, hyx, _⟩, ⟨_, hxy, _⟩⟩
    exact sub_eq_zero.mpr (le_antisymm hxy hyx)
  intro i j hij
  cases i <;> cases j <;> first | exact (hij rfl).elim | exact h | exact h.symm

private theorem identity_fit (t : Bool) : EqOn id (square.faceMap square.u t) (square.face t) := by
  intro z _
  let e := square.sourceFrame t
  have he (q : ℂ) : e q = edgeFrame (square.u ∘ square.corner t) q :=
    LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr (square.positive t).ne') q
  change z = square.u (square.corner t 0) + edgeFrame _ (e.symm (z - square.u (square.corner t 0)))
  rw [← he, e.apply_symm_apply, add_sub_cancel]

private theorem volume_square : volume squarePatch = 1 := by
  rw [squarePatch, volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  norm_num [Real.volume_Icc]

-- For the identity fit and exact data, the residual vanishes and both unit partials have norm one.
-- The facewise energy equals the single patch integral, namely 2, not twice that value.
example : square.energy id (fun _ => 1) ⟨1, zero_lt_one⟩ square.u = 2 := by
  rw [square.energy_eq_patchIntegral _ _ _ _ squarePatch id square_cover square_disjoint
    identity_fit]
  norm_num [fderiv_id, volume_square]
