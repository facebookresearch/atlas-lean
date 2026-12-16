/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.Euclidean.PitotTheorem
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import MathlibExt.Geometry.Euclidean.AnneTheorem


/-!
# Newton's theorem for tangential quadrilaterals

The incenter of a quadrilateral with strictly crossing diagonals is collinear with the diagonal
midpoints. For distinct midpoints, it belongs to their affine span. Tangency places the center in
the convex hull, and the tangent-triangle areas and Pitot's theorem give Anne's area equality.

## Main results

* `MathlibExt.Geometry.NewtonTangentialQuadrilateralWanted.newton_tangential_quadrilateral`

## Proof helpers

* `MathlibExt.Geometry.NewtonTangentialQuadrilateralWanted.tangent_area`
* `MathlibExt.Geometry.NewtonTangentialQuadrilateralWanted.tangent_halfplane`
* `MathlibExt.Geometry.NewtonTangentialQuadrilateralWanted.common_contact_impossible_of_ne_left`
* `MathlibExt.Geometry.NewtonTangentialQuadrilateralWanted.common_contact_impossible`
* `MathlibExt.Geometry.NewtonTangentialQuadrilateralWanted.incircle_not_collinear`
* `MathlibExt.Geometry.NewtonTangentialQuadrilateralWanted.diagonal_area_ne_zero`
* `MathlibExt.Geometry.NewtonTangentialQuadrilateralWanted.incircle_edge_bound`
* `MathlibExt.Geometry.NewtonTangentialQuadrilateralWanted.convex_combination_three`
* `MathlibExt.Geometry.NewtonTangentialQuadrilateralWanted.diagonal_coordinates`
* `MathlibExt.Geometry.NewtonTangentialQuadrilateralWanted.incircle_mem_convexHull`

## References

* *Tangential quadrilateral*, Wikipedia, sections "Incenter" and "Collinear points"
  (<https://en.wikipedia.org/wiki/Tangential_quadrilateral>).
* *Newton line*, Wikipedia, section "Properties" (<https://en.wikipedia.org/wiki/Newton_line>).
* N. Dergiades and D. M. Christodoulou, *The two incenters of an arbitrary convex
  quadrilateral*, Forum Geometricorum 17 (2017) 245–254, Theorem 3.
* P. Yiu, *Euclidean Geometry*, Section 10.3, Exercise 5
  (<https://web.archive.org/web/20161231155719/http://math.fau.edu/Yiu/EuclideanGeometryNotes.pdf>).
-/

@[expose] public section

namespace MathlibExt.Geometry.NewtonTangentialQuadrilateralWanted

open EuclideanGeometry EuclideanGeometry.Sphere
open scoped RealInnerProductSpace EuclideanSpace Affine

private theorem tangent_area {s : Sphere (EuclideanSpace ℝ (Fin 2))}
    {A B p : EuclideanSpace ℝ (Fin 2)}
    (hp : s.IsTangentAt p (line[ℝ, A, B])) (hseg : Wbtw ℝ A p B) :
    |orientedTriangleArea s.center A B| = s.radius * dist A B / 2 := by
  let ω := (positiveOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)).areaForm
  have ha := hp.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ℝ A B)
  have hb := hp.inner_left_eq_zero_of_mem (right_mem_affineSpan_pair ℝ A B)
  have hn : ⟪s.center - p, A - B⟫ = 0 := by
    simp only [vsub_eq_sub] at ha hb
    have he : A - B = (A - p) - (B - p) := by abel
    rw [real_inner_comm] at ha hb
    rw [he, inner_sub_right, ← neg_sub p s.center]
    simp only [inner_neg_left, ha, hb, neg_zero, sub_self]
  have hr : ‖s.center - p‖ = s.radius := by
    simpa only [dist_eq_norm, norm_sub_rev] using (mem_sphere.mp hp.mem_sphere)
  have hz : ω (p - B) (A - B) = 0 := by
    obtain ⟨t, ht, rfl⟩ := hseg
    have he : AffineMap.lineMap A B t - B = (1 - t) • (A - B) := by
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      module
    rw [he]
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    change (1 - t) * (positiveOrientation.areaForm (A - B) (A - B)) = 0
    rw [Orientation.areaForm_apply_self, mul_zero]
  have he : s.center - B = (s.center - p) + (p - B) := by abel
  change |ω (s.center - B) (A - B) / 2| = _
  rw [he, map_add, LinearMap.add_apply, hz, add_zero, abs_div,
    (by norm_num : |(2 : ℝ)| = 2)]
  rw [Orientation.abs_areaForm_of_orthogonal positiveOrientation hn, hr]
  rfl


private theorem tangent_halfplane {s : Sphere (EuclideanSpace ℝ (Fin 2))}
    {A B p q : EuclideanSpace ℝ (Fin 2)}
    (hp : s.IsTangentAt p (line[ℝ, A, B])) (hseg : Wbtw ℝ A p B) (hq : q ∈ s) :
    0 ≤ positiveOrientation.areaForm (s.center - A) (B - A) *
      positiveOrientation.areaForm (q - A) (B - A) := by
  let ρ : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) := positiveOrientation
  have ha := hp.inner_right_eq_zero_of_mem (left_mem_affineSpan_pair ℝ A B)
  have hb := hp.inner_right_eq_zero_of_mem (right_mem_affineSpan_pair ℝ A B)
  simp only [vsub_eq_sub] at ha hb
  have hperp : ⟪B - A, s.center - p⟫ = 0 := by
    have he : B - A = (B - p) - (A - p) := by abel
    rw [real_inner_comm, he, inner_sub_right]
    simp only [← neg_sub p s.center, inner_neg_left, ha, hb, neg_zero, sub_self]
  have hn : ‖s.center - p‖ = s.radius := by
    simpa only [dist_eq_norm, norm_sub_rev] using mem_sphere.mp hp.mem_sphere
  have hqnorm : ‖(s.center - p) - (q - p)‖ = s.radius := by
    have he : (s.center - p) - (q - p) = s.center - q := by abel
    rw [he]
    simpa only [dist_eq_norm, norm_sub_rev] using mem_sphere.mp hq
  have hinner : 0 ≤ ⟪s.center - p, q - p⟫ := by
    have he := congrArg (fun r : ℝ ↦ r ^ 2) hqnorm
    rw [norm_sub_sq_real, hn] at he
    nlinarith [sq_nonneg ‖q - p‖]
  have hz : ρ.areaForm (p - A) (B - A) = 0 := by
    obtain ⟨t, ht, rfl⟩ := hseg
    have he : AffineMap.lineMap A B t - A = t • (B - A) := by
      simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    rw [he, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [Orientation.areaForm_apply_self, mul_zero]
  have he₁ : s.center - A = (s.center - p) + (p - A) := by abel
  have he₂ : q - A = (q - p) + (p - A) := by abel
  change 0 ≤ ρ.areaForm (s.center - A) (B - A) * ρ.areaForm (q - A) (B - A)
  rw [he₁, he₂, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hz, add_zero,
    add_zero, ρ.areaForm_swap (s.center - p) (B - A), ρ.areaForm_swap (q - p) (B - A),
    neg_mul_neg]
  have he := ρ.inner_mul_inner_add_areaForm_mul_areaForm (B - A) (s.center - p) (q - p)
  rw [hperp, zero_mul, zero_add] at he
  rw [he]
  exact mul_nonneg (sq_nonneg _) hinner


private theorem common_contact_impossible_of_ne_left
    {A B C D X p : EuclideanSpace ℝ (Fin 2)}
    (hAC : Sbtw ℝ A X C) (hBD : Sbtw ℝ B X D)
    (hAB : Wbtw ℝ A p B) (hBC : Wbtw ℝ B p C)
    (hCD : Wbtw ℝ C p D) (hDA : Wbtw ℝ D p A) (hA : A ≠ p) : False := by
  let ρ : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) := positiveOrientation
  have hABray : SameRay ℝ (A - p) (p - B) := by
    simpa only [vsub_eq_sub, neg_one_smul, neg_sub] using hAB.sameRay_vsub.smul (-1 : ℝ)
  have hDAray : SameRay ℝ (A - p) (p - D) := by
    simpa only [vsub_eq_sub] using hDA.sameRay_vsub.symm
  have hACray : SameRay ℝ (A - p) (C - p) := by
    by_cases hB : B = p
    · have hD : p - D ≠ 0 := by
        rw [sub_ne_zero]
        intro h
        exact hBD.left_ne_right (hB.trans h)
      have hCDray : SameRay ℝ (p - D) (C - p) := by
        simpa only [vsub_eq_sub, neg_one_smul, neg_sub] using hCD.sameRay_vsub.smul (-1 : ℝ) |>.symm
      exact hDAray.trans hCDray (fun h ↦ (hD h).elim)
    · have hBCray : SameRay ℝ (p - B) (C - p) := by
        simpa only [vsub_eq_sub] using hBC.sameRay_vsub
      exact hABray.trans hBCray (fun h ↦ (sub_ne_zero.mpr (Ne.symm hB) h).elim)
  have hB : ⟪A - p, B - p⟫ ≤ 0 := by
    have h := (ρ.nonneg_inner_and_areaForm_eq_zero_iff_sameRay _ _).mpr hABray |>.1
    simpa only [← neg_sub B p, inner_neg_right, neg_nonneg] using h
  have hD : ⟪A - p, D - p⟫ ≤ 0 := by
    have h := (ρ.nonneg_inner_and_areaForm_eq_zero_iff_sameRay _ _).mpr hDAray |>.1
    simpa only [← neg_sub D p, inner_neg_right, neg_nonneg] using h
  have hC := (ρ.nonneg_inner_and_areaForm_eq_zero_iff_sameRay _ _).mpr hACray |>.1
  have hX : ⟪A - p, X - p⟫ ≤ 0 := by
    obtain ⟨t, ht, hX⟩ := hBD.wbtw
    have he : AffineMap.lineMap B D t - p = (1 - t) • (B - p) + t • (D - p) := by
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      module
    rw [← hX, he, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hB)
      (mul_nonpos_of_nonneg_of_nonpos ht.1 hD)
  obtain ⟨t, ht, hX'⟩ := hAC.mem_image_Ioo
  have he : AffineMap.lineMap A C t - p = (1 - t) • (A - p) + t • (C - p) := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  rw [← hX', he, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hX
  have hp : 0 < ⟪A - p, A - p⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hA))
  have hpos := mul_pos (sub_pos.mpr ht.2) hp
  have hnonneg := mul_nonneg ht.1.le hC
  linarith

private theorem common_contact_impossible
    {A B C D X p : EuclideanSpace ℝ (Fin 2)}
    (hAC : Sbtw ℝ A X C) (hBD : Sbtw ℝ B X D)
    (hAB : Wbtw ℝ A p B) (hBC : Wbtw ℝ B p C)
    (hCD : Wbtw ℝ C p D) (hDA : Wbtw ℝ D p A) : False := by
  by_cases hA : A = p
  · have hC : C ≠ p := fun h ↦ hAC.left_ne_right (hA.trans h.symm)
    exact common_contact_impossible_of_ne_left hAC.symm hBD hBC.symm hAB.symm
      hDA.symm hCD.symm hC
  · exact common_contact_impossible_of_ne_left hAC hBD hAB hBC hCD hDA hA

private theorem incircle_not_collinear
    {s : Sphere (EuclideanSpace ℝ (Fin 2))} {A B C D X : EuclideanSpace ℝ (Fin 2)}
    (hAC : Sbtw ℝ A X C) (hBD : Sbtw ℝ B X D)
    (hs : s.IsQuadrilateralIncircle A B C D) : ¬ Collinear ℝ {A, B, C, D} := by
  intro hcol
  obtain ⟨p, hp, hp'⟩ := hs.side_ab
  obtain ⟨q, hq, hq'⟩ := hs.side_bc
  obtain ⟨r, hr, hr'⟩ := hs.side_cd
  obtain ⟨t, ht, ht'⟩ := hs.side_da
  have hAp : A ∈ affineSpan ℝ {A, B, C, D} := subset_affineSpan ℝ _ (by simp)
  have hBp : B ∈ affineSpan ℝ {A, B, C, D} := subset_affineSpan ℝ _ (by simp)
  have hCp : C ∈ affineSpan ℝ {A, B, C, D} := subset_affineSpan ℝ _ (by simp)
  have hDp : D ∈ affineSpan ℝ {A, B, C, D} := subset_affineSpan ℝ _ (by simp)
  have hpp := AffineSubspace.mem_of_wbtw hp' hAp hBp
  have hqp := AffineSubspace.mem_of_wbtw hq' hBp hCp
  have hrp := AffineSubspace.mem_of_wbtw hr' hCp hDp
  have htp := AffineSubspace.mem_of_wbtw ht' hDp hAp
  by_cases hAB : A = B
  · have hBC : B ≠ C := by simpa only [← hAB] using hAC.left_ne_right
    have hline := hcol.affineSpan_eq_of_ne (by simp : B ∈ ({A, B, C, D} : Set _))
      (by simp : C ∈ ({A, B, C, D} : Set _)) hBC
    rw [← hline] at hpp hrp htp
    obtain rfl := hq.eq_of_mem_of_mem hp.mem_sphere hpp
    obtain rfl := hq.eq_of_mem_of_mem hr.mem_sphere hrp
    obtain rfl := hq.eq_of_mem_of_mem ht.mem_sphere htp
    exact common_contact_impossible hAC hBD hp' hq' hr' ht'
  · have hline := hcol.affineSpan_eq_of_ne (by simp : A ∈ ({A, B, C, D} : Set _))
      (by simp : B ∈ ({A, B, C, D} : Set _)) hAB
    rw [← hline] at hqp hrp htp
    obtain rfl := hp.eq_of_mem_of_mem hq.mem_sphere hqp
    obtain rfl := hp.eq_of_mem_of_mem hr.mem_sphere hrp
    obtain rfl := hp.eq_of_mem_of_mem ht.mem_sphere htp
    exact common_contact_impossible hAC hBD hp' hq' hr' ht'

private theorem diagonal_area_ne_zero
    {s : Sphere (EuclideanSpace ℝ (Fin 2))} {A B C D X : EuclideanSpace ℝ (Fin 2)}
    (hAC : Sbtw ℝ A X C) (hBD : Sbtw ℝ B X D)
    (hs : s.IsQuadrilateralIncircle A B C D) :
    positiveOrientation.areaForm (A - X) (B - X) ≠ 0 := by
  intro hz
  let ρ : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) := positiveOrientation
  have hu : A - X ≠ 0 := sub_ne_zero.mpr hAC.left_ne
  have hB : B ∈ line[ℝ, X, A] := by
    have hray : SameRay ℝ (A - X) (B - X) ∨ SameRay ℝ (A - X) (-(B - X)) := by
      by_cases hi : 0 ≤ ⟪A - X, B - X⟫
      · exact Or.inl ((ρ.nonneg_inner_and_areaForm_eq_zero_iff_sameRay _ _).mp ⟨hi, hz⟩)
      · apply Or.inr
        apply (ρ.nonneg_inner_and_areaForm_eq_zero_iff_sameRay _ _).mp
        exact ⟨by simpa only [inner_neg_right, neg_nonneg] using (le_of_not_ge hi), by
          rw [map_neg, hz, neg_zero]⟩
    rcases hray with h | h
    · obtain ⟨k, hk, he⟩ := h.exists_nonneg_left hu
      apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      refine ⟨k, ?_⟩
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, he]
      abel
    · obtain ⟨k, hk, he⟩ := h.exists_nonneg_left hu
      apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      refine ⟨-k, ?_⟩
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, neg_smul, he, neg_neg]
      abel
  have hC : C ∈ line[ℝ, X, A] := by
    simpa only [Set.pair_comm] using hAC.right_mem_affineSpan
  have hD : D ∈ line[ℝ, X, A] :=
    AffineSubspace.right_mem_of_wbtw hBD.wbtw hB (left_mem_affineSpan_pair ℝ X A) hBD.left_ne
  have hcol : Collinear ℝ {A, B, C, D} := by
    have hh := collinear_insert_insert_of_mem_affineSpan_pair hB hD
    have hsub : ({X, A} : Set _) ⊆ {B, D, X, A} := by
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      tauto
    have hh' := collinear_insert_iff_of_mem_affineSpan (s := ({B, D, X, A} : Set _))
      (p := C) (affineSpan_mono ℝ hsub hC)
    have hc := hh'.mpr hh
    exact hc.subset (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto)
  exact incircle_not_collinear hAC hBD hs hcol


private theorem incircle_edge_bound
    {s : Sphere (EuclideanSpace ℝ (Fin 2))} {A B C D X p q : EuclideanSpace ℝ (Fin 2)}
    {a b l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (hC : C - X = (-l) • (A - X)) (hD : D - X = (-m) • (B - X))
    (hI : s.center - X = a • (A - X) + b • (B - X))
    (hd : positiveOrientation.areaForm (A - X) (B - X) ≠ 0)
    (hp : s.IsTangentAt p (line[ℝ, A, B])) (hp' : Wbtw ℝ A p B)
    (hq : q ∈ s) (hq' : Wbtw ℝ C q D) : a + b ≤ 1 := by
  let ρ : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) := positiveOrientation
  let d := ρ.areaForm (A - X) (B - X)
  obtain ⟨t, ht, hqeq⟩ := hq'
  have hE : B - A = (B - X) - (A - X) := by abel
  have hP : s.center - A = (a - 1) • (A - X) + b • (B - X) := by
    calc
      s.center - A = (s.center - X) - (A - X) := by abel
      _ = _ := by rw [hI]; module
  have hQ : q - A = (-(1 - t) * l - 1) • (A - X) + (-t * m) • (B - X) := by
    have he : q - X = (1 - t) • (C - X) + t • (D - X) := by
      rw [← hqeq, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      module
    calc
      q - A = (q - X) - (A - X) := by abel
      _ = _ := by rw [he, hC, hD]; module
  have hPA : ρ.areaForm (s.center - A) (B - A) = (a + b - 1) * d := by
    dsimp [d]
    rw [hP, hE]
    generalize A - X = u, B - X = v
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      map_sub, smul_eq_mul, Orientation.areaForm_apply_self,
      ρ.areaForm_swap v u]
    ring
  have hQA : ρ.areaForm (q - A) (B - A) = -(1 + (1 - t) * l + t * m) * d := by
    dsimp [d]
    rw [hQ, hE]
    generalize A - X = u, B - X = v
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      map_sub, smul_eq_mul, Orientation.areaForm_apply_self,
      ρ.areaForm_swap v u]
    ring
  have hhalf := tangent_halfplane hp hp' hq
  change 0 ≤ ρ.areaForm (s.center - A) (B - A) * ρ.areaForm (q - A) (B - A) at hhalf
  rw [hPA, hQA] at hhalf
  have hk : 0 < 1 + (1 - t) * l + t * m := by
    have h₁ := mul_nonneg (sub_nonneg.mpr ht.2) hl.le
    have h₂ := mul_nonneg ht.1 hm.le
    linarith
  have hprod : 0 < (1 + (1 - t) * l + t * m) * d ^ 2 :=
    mul_pos hk (sq_pos_of_ne_zero hd)
  have he : 0 ≤ (1 - a - b) * ((1 + (1 - t) * l + t * m) * d ^ 2) := by
    convert hhalf using 1; ring
  by_contra! hbad
  have hneg : 1 - a - b < 0 := by linarith
  have hn := mul_neg_of_neg_of_pos hneg hprod
  linarith

private theorem convex_combination_three
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : Convex ℝ S)
    {A B X : EuclideanSpace ℝ (Fin 2)} (hA : A ∈ S) (hB : B ∈ S) (hX : X ∈ S)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    a • A + b • B + (1 - a - b) • X ∈ S := by
  have h₀ : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ ![a, b, 1 - a - b] i := by
    intro i hi
    fin_cases i <;> simp <;> linarith
  have h₁ : ∑ i : Fin 3, ![a, b, 1 - a - b] i = 1 := by
    simp [Fin.sum_univ_succ]
  have h₂ : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ![A, B, X] i ∈ S := by
    intro i hi
    fin_cases i
    · exact hA
    · exact hB
    · exact hX
  simpa [Fin.sum_univ_succ, add_assoc] using hS.sum_mem h₀ h₁ h₂

private theorem diagonal_coordinates
    {A B X P : EuclideanSpace ℝ (Fin 2)}
    (hd : positiveOrientation.areaForm (A - X) (B - X) ≠ 0) :
    ∃ a b : ℝ, P - X = a • (A - X) + b • (B - X) := by
  let ρ : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) := positiveOrientation
  have hli : LinearIndependent ℝ ![A - X, B - X] := by
    apply LinearIndependent.pair_iff.mpr
    intro a b he
    have h₁ := congrArg (fun z ↦ ρ.areaForm z (B - X)) he
    have h₂ := congrArg (fun z ↦ ρ.areaForm (A - X) z) he
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Orientation.areaForm_apply_self, map_zero, LinearMap.zero_apply, mul_zero, add_zero,
      zero_add] at h₁ h₂
    exact ⟨(mul_eq_zero.mp h₁).resolve_right hd, (mul_eq_zero.mp h₂).resolve_right hd⟩
  have hspan : Submodule.span ℝ ({A - X, B - X} : Set _) = ⊤ := by
    have hrange : Set.range ![A - X, B - X] = ({A - X, B - X} : Set _) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · intro hz
        rcases hz with hz | hz
        · exact ⟨0, hz.symm⟩
        · exact ⟨1, (Set.mem_singleton_iff.mp hz).symm⟩
    rw [← hrange]
    exact hli.span_eq_top_of_card_eq_finrank (by simp)
  have hmem : P - X ∈ Submodule.span ℝ {A - X, B - X} := by rw [hspan]; trivial
  obtain ⟨a, b, he⟩ := Submodule.mem_span_pair.mp hmem
  exact ⟨a, b, he.symm⟩

private theorem incircle_mem_convexHull
    {s : Sphere (EuclideanSpace ℝ (Fin 2))} {A B C D X : EuclideanSpace ℝ (Fin 2)}
    (hAC : Sbtw ℝ A X C) (hBD : Sbtw ℝ B X D)
    (hs : s.IsQuadrilateralIncircle A B C D) : s.center ∈ convexHull ℝ {A, B, C, D} := by
  let ρ : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) := positiveOrientation
  have hd := diagonal_area_ne_zero hAC hBD hs
  obtain ⟨l, hl, hC⟩ := hAC.wbtw.sameRay_vsub.exists_pos_left
    (by simpa only [vsub_eq_sub] using (sub_ne_zero.mpr hAC.ne_left))
    (by simpa only [vsub_eq_sub] using (sub_ne_zero.mpr hAC.right_ne))
  obtain ⟨m, hm, hD⟩ := hBD.wbtw.sameRay_vsub.exists_pos_left
    (by simpa only [vsub_eq_sub] using (sub_ne_zero.mpr hBD.ne_left))
    (by simpa only [vsub_eq_sub] using (sub_ne_zero.mpr hBD.right_ne))
  have hC' : C - X = (-l) • (A - X) := by
    simpa only [vsub_eq_sub, ← neg_sub A X, smul_neg, neg_smul] using hC.symm
  have hD' : D - X = (-m) • (B - X) := by
    simpa only [vsub_eq_sub, ← neg_sub B X, smul_neg, neg_smul] using hD.symm
  obtain ⟨a, b, hI⟩ := diagonal_coordinates (P := s.center) hd
  have hA' : A - X = (-l⁻¹) • (C - X) := by
    rw [hC', smul_smul]
    simp [hl.ne']
  have hB' : B - X = (-m⁻¹) • (D - X) := by
    rw [hD', smul_smul]
    simp [hm.ne']
  have hIC : s.center - X = b • (B - X) + (-a / l) • (C - X) := by
    rw [hI, hC', smul_smul]
    simp only [neg_div, neg_mul_neg, div_mul_cancel₀ _ hl.ne']
    module
  have hICD : s.center - X = (-a / l) • (C - X) + (-b / m) • (D - X) := by
    rw [hI, hC', hD', smul_smul, smul_smul]
    simp only [neg_div, neg_mul_neg, div_mul_cancel₀ _ hl.ne', div_mul_cancel₀ _ hm.ne']
  have hIDA : s.center - X = (-b / m) • (D - X) + a • (A - X) := by
    rw [hI, hD', smul_smul]
    simp only [neg_div, neg_mul_neg, div_mul_cancel₀ _ hm.ne']
    module
  have hdBC : ρ.areaForm (B - X) (C - X) ≠ 0 := by
    rw [hC', map_smul, smul_eq_mul, ρ.areaForm_swap (B - X) (A - X)]
    exact mul_ne_zero (neg_ne_zero.mpr hl.ne') (neg_ne_zero.mpr hd)
  have hdCD : ρ.areaForm (C - X) (D - X) ≠ 0 := by
    rw [hC', hD']
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_ne_zero (neg_ne_zero.mpr hm.ne')
      (mul_ne_zero (neg_ne_zero.mpr hl.ne') hd)
  have hdDA : ρ.areaForm (D - X) (A - X) ≠ 0 := by
    rw [hD', map_smul, LinearMap.smul_apply, smul_eq_mul,
      ρ.areaForm_swap (B - X) (A - X)]
    exact mul_ne_zero (neg_ne_zero.mpr hm.ne') (neg_ne_zero.mpr hd)
  obtain ⟨p, hp, hp'⟩ := hs.side_ab
  obtain ⟨q, hq, hq'⟩ := hs.side_bc
  obtain ⟨r, hr, hr'⟩ := hs.side_cd
  obtain ⟨t, ht, ht'⟩ := hs.side_da
  have hAB := incircle_edge_bound hl hm hC' hD' hI hd hp hp' hr.mem_sphere hr'
  have hBC := incircle_edge_bound hm (inv_pos.mpr hl) hD' hA' hIC hdBC hq hq'
    ht.mem_sphere ht'
  have hCD := incircle_edge_bound (inv_pos.mpr hl) (inv_pos.mpr hm) hA' hB' hICD hdCD
    hr hr' hp.mem_sphere hp'
  have hDA := incircle_edge_bound (inv_pos.mpr hm) hl hB' hC' hIDA hdDA ht ht'
    hq.mem_sphere hq'
  have hA : A ∈ convexHull ℝ {A, B, C, D} := subset_convexHull ℝ _ (by simp)
  have hB : B ∈ convexHull ℝ {A, B, C, D} := subset_convexHull ℝ _ (by simp)
  have hC₀ : C ∈ convexHull ℝ {A, B, C, D} := subset_convexHull ℝ _ (by simp)
  have hD₀ : D ∈ convexHull ℝ {A, B, C, D} := subset_convexHull ℝ _ (by simp)
  have hX := (convex_convexHull ℝ _).mem_of_wbtw hAC.wbtw hA hC₀
  have hmem {U V : EuclideanSpace ℝ (Fin 2)} {u v : ℝ}
      (hU : U ∈ convexHull ℝ {A, B, C, D}) (hV : V ∈ convexHull ℝ {A, B, C, D})
      (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1)
      (he : s.center - X = u • (U - X) + v • (V - X)) :
      s.center ∈ convexHull ℝ {A, B, C, D} := by
    have hh := convex_combination_three (convex_convexHull ℝ _) hU hV hX hu hv huv
    have he' : u • U + v • V + (1 - u - v) • X = s.center := by
      linear_combination (norm := module) -he
    rwa [he'] at hh
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · exact hmem hA hB ha hb hAB hI
  · exact hmem hA hD₀ ha (div_nonneg (neg_nonneg.mpr hb) hm.le) (by linarith)
      (by simpa only [add_comm] using hIDA)
  · exact hmem hC₀ hB (div_nonneg (neg_nonneg.mpr ha) hl.le) hb (by linarith)
      (by simpa only [add_comm] using hIC)
  · exact hmem hC₀ hD₀ (div_nonneg (neg_nonneg.mpr ha) hl.le)
      (div_nonneg (neg_nonneg.mpr hb) hm.le) hCD hICD


/-- **Newton's theorem for tangential quadrilaterals.** Let `ABCD` be a convex quadrilateral of the
Euclidean plane, with diagonals `AC` and `BD` meeting in a point `X` strictly between the endpoints
of each. If `ABCD` has an inscribed circle with center `I` (a positive-radius sphere tangent to each
side line at a point of the closed side), then `I` and the diagonal midpoints `M` of `AC` and `N` of
`BD` are collinear; when the midpoints are distinct, `I` lies on the line `MN`. The proof combines
Pitot's theorem (equal opposite side sums) with Anne's theorem applied to the incenter.

Source: *Tangential quadrilateral*, Wikipedia, sections "Incenter" and "Collinear points"
(<https://en.wikipedia.org/wiki/Tangential_quadrilateral>).

Source: *Newton line*, Wikipedia, section "Properties" (<https://en.wikipedia.org/wiki/Newton_line>).

Source: N. Dergiades and D. M. Christodoulou, *The two incenters of an arbitrary convex
quadrilateral*, Forum Geometricorum 17 (2017) 245–254, Theorem 3.

Source: P. Yiu, *Euclidean Geometry*, Section 10.3, Exercise 5
(<https://web.archive.org/web/20161231155719/http://math.fau.edu/Yiu/EuclideanGeometryNotes.pdf>). -/
public theorem newton_tangential_quadrilateral
    {A B C D X I : EuclideanSpace ℝ (Fin 2)}
    (hAC : Sbtw ℝ A X C) (hBD : Sbtw ℝ B X D)
    (hI : ∃ s : Sphere (EuclideanSpace ℝ (Fin 2)),
      s.IsQuadrilateralIncircle A B C D ∧ s.center = I) :
    let M := midpoint ℝ A C
    let N := midpoint ℝ B D
    Collinear ℝ ({I, M, N} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (M ≠ N → I ∈ affineSpan ℝ ({M, N} : Set (EuclideanSpace ℝ (Fin 2))))
    := by
  intro M N
  by_cases hMN : M = N
  · rw [hMN]
    constructor
    · simpa using collinear_pair ℝ I N
    · intro h
      exact (h rfl).elim
  · obtain ⟨s, hs, rfl⟩ := hI
    have hHull : s.center ∈ convexHull ℝ {A, B, C, D} :=
      incircle_mem_convexHull hAC hBD hs
    obtain ⟨p, hp, hp'⟩ := hs.side_ab
    obtain ⟨q, hq, hq'⟩ := hs.side_bc
    obtain ⟨r, hr, hr'⟩ := hs.side_cd
    obtain ⟨t, ht, ht'⟩ := hs.side_da
    have hAB := tangent_area hp hp'
    have hBC := tangent_area hq hq'
    have hCD := tangent_area hr hr'
    have hDA := tangent_area ht ht'
    have hArea : |orientedTriangleArea s.center A B| + |orientedTriangleArea s.center C D| =
        |orientedTriangleArea s.center B C| + |orientedTriangleArea s.center D A| := by
      rw [hAB, hBC, hCD, hDA]
      calc
        s.radius * dist A B / 2 + s.radius * dist C D / 2 =
            s.radius * (dist A B + dist C D) / 2 := by ring
        _ = s.radius * (dist B C + dist D A) / 2 := by rw [hs.opposite_dist_add_eq]
        _ = s.radius * dist B C / 2 + s.radius * dist D A / 2 := by ring
    have hLine : s.center ∈ affineSpan ℝ {M, N} :=
      ((anne_theorem hAC hBD hHull).mp hArea).resolve_left hMN
    exact ⟨collinear_insert_of_mem_affineSpan_pair hLine, fun _ ↦ hLine⟩

end MathlibExt.Geometry.NewtonTangentialQuadrilateralWanted
