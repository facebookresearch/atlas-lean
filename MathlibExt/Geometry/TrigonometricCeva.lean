/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import MathlibExt.Geometry.Affine.CevaConverse

/-!
# Trigonometric form of Ceva's theorem

In a two-dimensional real Euclidean affine space, the cevian segments of a nondegenerate
triangle through strictly interior side points are concurrent if and only if the products of
the sines of the two cyclic triples of angles at the vertices agree. The sine products are
related to the side ratios of Ceva's theorem by computing, for each cevian, the sines of the
angles it makes with the two sides through its vertex. Every cevian lies in the closed
triangle, any two cevians meet, and no two cevian lines are parallel.

## Main results

* `MathlibExt.Geometry.TrigonometricCevaWanted.trigonometric_ceva`: the trigonometric form of
  Ceva's theorem.
* `MathlibExt.Geometry.TrigonometricCevaWanted.trigonometric_ceva_of_sbtw`: the same
  result with no dimension hypothesis.

## References

* Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Fact 5.1.2, p. 42,
  <https://kskedlaya.org/geometryunbound/gu-060118.pdf>.
* Roger A. Johnson, *Modern Geometry* (1929), §216, p. 147,
  <https://archive.org/details/bwb_P9-AFM-481>.
* Alexander Bogomolny, *Trigonometric Form of Ceva's Theorem*, accessed 2026-11-30,
  <https://www.cut-the-knot.org/triangle/TrigCeva.shtml>.
-/

@[expose] public section

set_option autoImplicit false

open scoped Affine BigOperators EuclideanGeometry RealInnerProductSpace

namespace MathlibExt.Geometry.TrigonometricCevaWanted

private theorem idx_add1_ne : ∀ i : Fin 3, i + 1 ≠ i := by decide

private theorem idx_add2_ne : ∀ i : Fin 3, i + 2 ≠ i := by decide

private theorem idx_add12_ne : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide

private theorem idx_sh1 : ∀ i : Fin 3, (i + 1) + 1 = i + 2 := by decide

private theorem idx_sh2 : ∀ i : Fin 3, (i + 1) + 2 = i := by decide

private theorem idx_sh3 : ∀ i : Fin 3, (i + 2) + 1 = i := by decide

private theorem idx_sh4 : ∀ i : Fin 3, (i + 2) + 2 = i + 1 := by decide

private theorem idx_cases : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide

private theorem sideParam {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (hd : ∀ i, Sbtw ℝ (t.points (i + 1)) (d i) (t.points (i + 2))) (i : Fin 3) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) r := by
  obtain ⟨⟨r, hr, h⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp (hd i)
  exact ⟨r, hr, h.symm⟩

private theorem vertNe {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) {i j : Fin 3}
    (hij : i ≠ j) : t.points i ≠ t.points j :=
  t.independent.injective.ne hij

private theorem sideIndep {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (i : Fin 3) :
    ∀ a b : ℝ, a • (t.points (i + 1) -ᵥ t.points i) + b • (t.points (i + 2) -ᵥ t.points i) = 0 →
      a = 0 ∧ b = 0 := by
  have hLI := (affineIndependent_iff_linearIndependent_vsub ℝ t.points i).mp t.independent
  have h12 : (⟨i + 1, idx_add1_ne i⟩ : { x // x ≠ i }) ≠ ⟨i + 2, idx_add2_ne i⟩ := by
    intro hcon
    exact idx_add12_ne i (congrArg Subtype.val hcon)
  have hPair := (LinearIndepOn.pair_iff _ h12).mp (hLI.linearIndepOn _)
  intro a b hab
  exact hPair a b hab

private theorem wExp {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (r : Fin 3 → ℝ)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)) (i : Fin 3) :
    d i -ᵥ t.points i
      = (1 - r i) • (t.points (i + 1) -ᵥ t.points i)
        + (r i) • (t.points (i + 2) -ᵥ t.points i) := by
  rw [hdr i, AffineMap.lineMap_vsub, AffineMap.lineMap_apply_module]

private theorem cevianNeSmul {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (r : Fin 3 → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i))
    (i : Fin 3) (s : ℝ) :
    d i -ᵥ t.points i ≠ s • (t.points (i + 1) -ᵥ t.points i) ∧
      d i -ᵥ t.points i ≠ s • (t.points (i + 2) -ᵥ t.points i) := by
  have hw := wExp t d r hdr i
  have ha : (0 : ℝ) < 1 - r i := sub_pos.mpr (hr i).2
  have hb : (0 : ℝ) < r i := (hr i).1
  constructor
  · intro hmul
    rw [hmul] at hw
    have h2 : ((1 - r i) - s) • (t.points (i + 1) -ᵥ t.points i)
        + (r i) • (t.points (i + 2) -ᵥ t.points i) = 0 := by
      have hsub : ((1 - r i) - s) • (t.points (i + 1) -ᵥ t.points i)
          + (r i) • (t.points (i + 2) -ᵥ t.points i)
          = ((1 - r i) • (t.points (i + 1) -ᵥ t.points i)
            + (r i) • (t.points (i + 2) -ᵥ t.points i))
            - s • (t.points (i + 1) -ᵥ t.points i) := by
        module
      rw [hsub, ← hw, sub_self]
    exact (ne_of_gt hb) (sideIndep t i _ _ h2).2
  · intro hmul
    rw [hmul] at hw
    have h2 : (1 - r i) • (t.points (i + 1) -ᵥ t.points i)
        + ((r i) - s) • (t.points (i + 2) -ᵥ t.points i) = 0 := by
      have hsub : (1 - r i) • (t.points (i + 1) -ᵥ t.points i)
          + ((r i) - s) • (t.points (i + 2) -ᵥ t.points i)
          = ((1 - r i) • (t.points (i + 1) -ᵥ t.points i)
            + (r i) • (t.points (i + 2) -ᵥ t.points i))
            - s • (t.points (i + 2) -ᵥ t.points i) := by
        module
      rw [hsub, ← hw, sub_self]
    exact (ne_of_gt ha) (sideIndep t i _ _ h2).1

private theorem angleMem {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (r : Fin 3 → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i))
    (i : Fin 3) :
    ∠ (t.points (i + 2)) (t.points i) (d i) ∈ Set.Ioo 0 Real.pi ∧
      ∠ (t.points (i + 1)) (t.points i) (d i) ∈ Set.Ioo 0 Real.pi ∧
      0 < Real.sin (∠ (t.points (i + 2)) (t.points i) (d i)) ∧
      0 < Real.sin (∠ (t.points (i + 1)) (t.points i) (d i)) := by
  have hα0 : ∠ (t.points (i + 2)) (t.points i) (d i) ≠ 0 := by
    change InnerProductGeometry.angle (_ -ᵥ _) (_ -ᵥ _) ≠ 0
    intro hcon
    rw [InnerProductGeometry.angle_eq_zero_iff] at hcon
    obtain ⟨-, s, -, hmul⟩ := hcon
    exact (cevianNeSmul t d r hr hdr i s).2 hmul
  have hαπ : ∠ (t.points (i + 2)) (t.points i) (d i) ≠ Real.pi := by
    change InnerProductGeometry.angle (_ -ᵥ _) (_ -ᵥ _) ≠ Real.pi
    intro hcon
    rw [InnerProductGeometry.angle_eq_pi_iff] at hcon
    obtain ⟨-, s, -, hmul⟩ := hcon
    exact (cevianNeSmul t d r hr hdr i s).2 hmul
  have hβ0 : ∠ (t.points (i + 1)) (t.points i) (d i) ≠ 0 := by
    change InnerProductGeometry.angle (_ -ᵥ _) (_ -ᵥ _) ≠ 0
    intro hcon
    rw [InnerProductGeometry.angle_eq_zero_iff] at hcon
    obtain ⟨-, s, -, hmul⟩ := hcon
    exact (cevianNeSmul t d r hr hdr i s).1 hmul
  have hβπ : ∠ (t.points (i + 1)) (t.points i) (d i) ≠ Real.pi := by
    change InnerProductGeometry.angle (_ -ᵥ _) (_ -ᵥ _) ≠ Real.pi
    intro hcon
    rw [InnerProductGeometry.angle_eq_pi_iff] at hcon
    obtain ⟨-, s, -, hmul⟩ := hcon
    exact (cevianNeSmul t d r hr hdr i s).1 hmul
  have hα : ∠ (t.points (i + 2)) (t.points i) (d i) ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) hα0.symm,
      lt_of_le_of_ne (EuclideanGeometry.angle_le_pi _ _ _) hαπ⟩
  have hβ : ∠ (t.points (i + 1)) (t.points i) (d i) ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) hβ0.symm,
      lt_of_le_of_ne (EuclideanGeometry.angle_le_pi _ _ _) hβπ⟩
  exact ⟨hα, hβ, Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2,
    Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2⟩

private theorem sinAnglePosCombo {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hindep : ∀ p q : ℝ, p • u + q • v = 0 → p = 0 ∧ q = 0) :
    Real.sin (InnerProductGeometry.angle u (a • u + b • v)) * (‖u‖ * ‖a • u + b • v‖)
      = b * Real.sqrt (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪u, v⟫) := by
  have hu : u ≠ 0 := by
    intro hcon
    exact one_ne_zero (hindep 1 0 (by simp [hcon])).1
  have ha' : a ≠ 0 := ne_of_gt ha
  have hc : 0 < b / a := div_pos hb ha
  have hsum : u + (b / a) • v ≠ 0 := by
    intro hcon
    have h1 : (1 : ℝ) • u + (b / a) • v = 0 := by simpa using hcon
    exact one_ne_zero (hindep 1 _ h1).1
  have hac : a * (b / a) = b := by
    rw [mul_comm a, div_mul_cancel₀ _ ha']
  have hw' : a • u + b • v = a • (u + (b / a) • v) := by
    rw [smul_add, smul_smul, hac]
  have hβ : InnerProductGeometry.angle u (a • u + b • v)
      = InnerProductGeometry.angle u (u + (b / a) • v) := by
    rw [hw', InnerProductGeometry.angle_smul_right_of_pos _ _ ha]
  have hsin := InnerProductGeometry.sin_angle_add hu hsum
  have hE : ⟪u, u⟫ * ⟪(b / a) • v, (b / a) • v⟫ - ⟪u, (b / a) • v⟫ * ⟪u, (b / a) • v⟫
      = (b / a) * (b / a) * (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪u, v⟫) := by
    simp only [real_inner_smul_left, real_inner_smul_right]
    ring
  have hsqrt : Real.sqrt (⟪u, u⟫ * ⟪(b / a) • v, (b / a) • v⟫
      - ⟪u, (b / a) • v⟫ * ⟪u, (b / a) • v⟫)
      = (b / a) * Real.sqrt (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪u, v⟫) := by
    rw [hE, ← pow_two (b / a), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hc)]
  have hnorm : ‖a • u + b • v‖ = a * ‖u + (b / a) • v‖ := by
    rw [hw', norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hsum' : ‖u + (b / a) • v‖ ≠ 0 := norm_ne_zero_iff.mpr hsum
  have hD : ‖u‖ * ‖u + (b / a) • v‖ ≠ 0 := mul_ne_zero hu' hsum'
  rw [hβ, hsin, hsqrt, hnorm]
  field_simp

private theorem sineEq {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (r : Fin 3 → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i))
    (i : Fin 3) :
    (r i) * (‖t.points (i + 2) -ᵥ t.points i‖
        * Real.sin (∠ (t.points (i + 2)) (t.points i) (d i)))
      = (1 - r i) * (‖t.points (i + 1) -ᵥ t.points i‖
        * Real.sin (∠ (t.points (i + 1)) (t.points i) (d i))) := by
  have ha : (0 : ℝ) < 1 - r i := sub_pos.mpr (hr i).2
  have hb : (0 : ℝ) < r i := (hr i).1
  have hw := wExp t d r hdr i
  have hindep : ∀ p q : ℝ, p • (t.points (i + 1) -ᵥ t.points i)
      + q • (t.points (i + 2) -ᵥ t.points i) = 0 → p = 0 ∧ q = 0 :=
    sideIndep t i
  have hindep' : ∀ p q : ℝ, p • (t.points (i + 2) -ᵥ t.points i)
      + q • (t.points (i + 1) -ᵥ t.points i) = 0 → p = 0 ∧ q = 0 := by
    intro p q h
    have h' : q • (t.points (i + 1) -ᵥ t.points i)
        + p • (t.points (i + 2) -ᵥ t.points i) = 0 := by
      rw [add_comm]
      exact h
    obtain ⟨hq, hp⟩ := hindep q p h'
    exact ⟨hp, hq⟩
  have S1 := sinAnglePosCombo (t.points (i + 1) -ᵥ t.points i)
    (t.points (i + 2) -ᵥ t.points i) (1 - r i) (r i) ha hb hindep
  rw [← hw] at S1
  have S2 := sinAnglePosCombo (t.points (i + 2) -ᵥ t.points i)
    (t.points (i + 1) -ᵥ t.points i) (r i) (1 - r i) hb ha hindep'
  have hadd : (r i) • (t.points (i + 2) -ᵥ t.points i)
      + (1 - r i) • (t.points (i + 1) -ᵥ t.points i) = d i -ᵥ t.points i := by
    rw [add_comm]
    exact hw.symm
  have hG : ⟪t.points (i + 2) -ᵥ t.points i, t.points (i + 2) -ᵥ t.points i⟫
      * ⟪t.points (i + 1) -ᵥ t.points i, t.points (i + 1) -ᵥ t.points i⟫
      - ⟪t.points (i + 2) -ᵥ t.points i, t.points (i + 1) -ᵥ t.points i⟫
        * ⟪t.points (i + 2) -ᵥ t.points i, t.points (i + 1) -ᵥ t.points i⟫
      = ⟪t.points (i + 1) -ᵥ t.points i, t.points (i + 1) -ᵥ t.points i⟫
        * ⟪t.points (i + 2) -ᵥ t.points i, t.points (i + 2) -ᵥ t.points i⟫
        - ⟪t.points (i + 1) -ᵥ t.points i, t.points (i + 2) -ᵥ t.points i⟫
          * ⟪t.points (i + 1) -ᵥ t.points i, t.points (i + 2) -ᵥ t.points i⟫ := by
    rw [real_inner_comm (t.points (i + 1) -ᵥ t.points i)
      (t.points (i + 2) -ᵥ t.points i)]
    ring
  rw [hadd, hG] at S2
  change (r i) * (‖t.points (i + 2) -ᵥ t.points i‖ * Real.sin
      (InnerProductGeometry.angle (t.points (i + 2) -ᵥ t.points i) (d i -ᵥ t.points i)))
    = (1 - r i) * (‖t.points (i + 1) -ᵥ t.points i‖ * Real.sin
      (InnerProductGeometry.angle (t.points (i + 1) -ᵥ t.points i) (d i -ᵥ t.points i)))
  have hcomb : ((r i) * (‖t.points (i + 2) -ᵥ t.points i‖ * Real.sin
      (InnerProductGeometry.angle (t.points (i + 2) -ᵥ t.points i) (d i -ᵥ t.points i)))
      - (1 - r i) * (‖t.points (i + 1) -ᵥ t.points i‖ * Real.sin
        (InnerProductGeometry.angle (t.points (i + 1) -ᵥ t.points i) (d i -ᵥ t.points i))))
      * ‖d i -ᵥ t.points i‖ = 0 := by
    linear_combination (r i) * S2 - (1 - r i) * S1
  have hw0 : d i -ᵥ t.points i ≠ 0 := by
    have hns := (cevianNeSmul t d r hr hdr i 0).1
    simpa using hns
  have hwne : ‖d i -ᵥ t.points i‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  have hfin := (mul_eq_zero.mp hcomb).resolve_right hwne
  exact sub_eq_zero.mp hfin

private theorem dSuccVSub {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (r : Fin 3 → ℝ)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i))
    (i : Fin 3) :
    d (i + 1) -ᵥ t.points i
      = (1 - r (i + 1)) • (t.points (i + 2) -ᵥ t.points i) := by
  have hdi1 := hdr (i + 1)
  rw [idx_sh1 i, idx_sh2 i] at hdi1
  rw [hdi1, AffineMap.lineMap_vsub, AffineMap.lineMap_apply_module, vsub_self,
    smul_zero, add_zero]

private theorem dPredVSub {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (r : Fin 3 → ℝ)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i))
    (i : Fin 3) :
    d (i + 2) -ᵥ t.points i = (r (i + 2)) • (t.points (i + 1) -ᵥ t.points i) := by
  have hdi2 := hdr (i + 2)
  rw [idx_sh3 i, idx_sh4 i] at hdi2
  rw [hdi2, AffineMap.lineMap_vsub, AffineMap.lineMap_apply_module, vsub_self,
    smul_zero, zero_add]

private theorem cevianMeetPair {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (r : Fin 3 → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i))
    (i : Fin 3) :
    ∃ q : P, Wbtw ℝ (t.points i) q (d i) ∧ Wbtw ℝ (t.points (i + 1)) q (d (i + 1)) := by
  set Dd : ℝ := 1 - r (i + 1) + r i * r (i + 1) with hDd_def
  set tt : ℝ := (1 - r (i + 1)) / Dd with htt_def
  set ss : ℝ := (r i) / Dd with hss_def
  have hDd : 0 < Dd := by
    rw [hDd_def]
    exact add_pos (sub_pos.mpr (hr (i + 1)).2) (mul_pos (hr i).1 (hr (i + 1)).1)
  have hDd' : Dd ≠ 0 := hDd.ne'
  have htt : tt ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [htt_def]
    refine ⟨div_pos (sub_pos.mpr (hr (i + 1)).2) hDd, ?_⟩
    rw [div_lt_one hDd]
    linarith [hDd_def, mul_pos (hr i).1 (hr (i + 1)).1]
  have hss : ss ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hss_def]
    refine ⟨div_pos (hr i).1 hDd, ?_⟩
    rw [div_lt_one hDd, hDd_def]
    have hpos : (0 : ℝ) < (1 - r i) * (1 - r (i + 1)) :=
      mul_pos (sub_pos.mpr (hr i).2) (sub_pos.mpr (hr (i + 1)).2)
    linarith [hpos]
  have e1 : tt * (1 - r i) = 1 - ss := by
    rw [htt_def, hss_def]
    field_simp
    rw [hDd_def]
    ring
  have e2 : tt * (r i) = ss * (1 - r (i + 1)) := by
    rw [htt_def, hss_def]
    field_simp
  have hw0 := wExp t d r hdr i
  have hDj := dSuccVSub t d r hdr i
  refine ⟨AffineMap.lineMap (t.points i) (d i) tt, ?_, ?_⟩
  · exact wbtw_lineMap_iff.mpr (Or.inr ⟨htt.1.le, htt.2.le⟩)
  · have hq : AffineMap.lineMap (t.points i) (d i) tt -ᵥ t.points i
        = tt • ((1 - r i) • (t.points (i + 1) -ᵥ t.points i)
          + (r i) • (t.points (i + 2) -ᵥ t.points i)) := by
      rw [AffineMap.lineMap_vsub_left, hw0]
    have hR : AffineMap.lineMap (t.points (i + 1)) (d (i + 1)) ss -ᵥ t.points i
        = (1 - ss) • (t.points (i + 1) -ᵥ t.points i)
          + ss • ((1 - r (i + 1)) • (t.points (i + 2) -ᵥ t.points i)) := by
      rw [AffineMap.lineMap_vsub, hDj, AffineMap.lineMap_apply_module]
    have hEq : AffineMap.lineMap (t.points i) (d i) tt -ᵥ t.points i
        = AffineMap.lineMap (t.points (i + 1)) (d (i + 1)) ss -ᵥ t.points i := by
      rw [hq, hR, smul_add, smul_smul, smul_smul, e1, e2]
      module
    have heq : AffineMap.lineMap (t.points i) (d i) tt
        = AffineMap.lineMap (t.points (i + 1)) (d (i + 1)) ss :=
      vsub_left_injective _ hEq
    rw [heq]
    exact wbtw_lineMap_iff.mpr (Or.inr ⟨hss.1.le, hss.2.le⟩)

private theorem normProdEq {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) :
    ∏ i, ‖t.points (i + 1) -ᵥ t.points i‖
      = ∏ i, ‖t.points (i + 2) -ᵥ t.points i‖ := by
  have hN : ∀ x y : P, ‖x -ᵥ y‖ = ‖y -ᵥ x‖ := by
    intro x y
    rw [← neg_vsub_eq_vsub_rev, norm_neg]
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have e1 : (0 : Fin 3) + 1 = 1 := by decide
  have e2 : (1 : Fin 3) + 1 = 2 := by decide
  have e3 : (2 : Fin 3) + 1 = 0 := by decide
  have e4 : (0 : Fin 3) + 2 = 2 := by decide
  have e5 : (1 : Fin 3) + 2 = 0 := by decide
  have e6 : (2 : Fin 3) + 2 = 1 := by decide
  rw [e1, e2, e3, e4, e5, e6, hN (t.points 2) (t.points 0),
    hN (t.points 0) (t.points 1), hN (t.points 1) (t.points 2)]
  ring

private theorem cevianMeet {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (r : Fin 3 → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)) :
    Pairwise (fun i j => ∃ q : P,
      Wbtw ℝ (t.points i) q (d i) ∧ Wbtw ℝ (t.points j) q (d j)) := by
  intro i j hij
  have hcases : j = i + 1 ∨ j = i + 2 := by
    rcases idx_cases i j with hj | hj | hj
    · exact absurd hj.symm hij
    · exact Or.inl hj
    · exact Or.inr hj
  rcases hcases with rfl | rfl
  · exact cevianMeetPair t d r hr hdr i
  · obtain ⟨q, h1, h2⟩ := cevianMeetPair t d r hr hdr (i + 2)
    rw [idx_sh3 i] at h2
    exact ⟨q, h2, h1⟩

private theorem sideLineMeet {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) {i j l : Fin 3}
    (hil : i ≠ l) {q : P}
    (h₁ : q ∈ line[ℝ, t.points i, t.points j])
    (h₂ : q ∈ line[ℝ, t.points j, t.points l]) : q = t.points j := by
  have hs : ({i, j} : Set (Fin 3)) ∩ {j, l} = {j} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  have hm : q ∈ affineSpan ℝ (t.points '' (({i, j} : Set (Fin 3)) ∩ {j, l})) := by
    rw [← t.independent.inf_affineSpan_eq_affineSpan_inter]
    change (q ∈ affineSpan ℝ (t.points '' {i, j})) ∧ (q ∈ affineSpan ℝ (t.points '' {j, l}))
    exact ⟨by simpa only [Set.image_insert_eq, Set.image_singleton] using h₁,
      by simpa only [Set.image_insert_eq, Set.image_singleton] using h₂⟩
  rwa [hs, Set.image_singleton, AffineSubspace.mem_affineSpan_singleton] at hm

private theorem cevianLineNe {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (hd : ∀ i, Sbtw ℝ (t.points (i + 1)) (d i) (t.points (i + 2)))
    (r : Fin 3 → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i))
    (i j : Fin 3) (hij : i ≠ j) :
    ¬ (line[ℝ, t.points i, d i]).Parallel (line[ℝ, t.points j, d j]) := by
  intro hpar
  obtain ⟨q, hqi, hqj⟩ := cevianMeet t d r hr hdr hij
  have hqi' : q ∈ line[ℝ, t.points i, d i] := hqi.mem_affineSpan
  have hqj' : q ∈ line[ℝ, t.points j, d j] := hqj.mem_affineSpan
  have hL : line[ℝ, t.points i, d i] = line[ℝ, t.points j, d j] :=
    (AffineSubspace.eq_iff_direction_eq_of_mem hqi' hqj').2 hpar.direction_eq
  have hp : t.points j ∈ line[ℝ, t.points i, d i] := by
    rw [hL]
    exact left_mem_affineSpan_pair _ _ _
  have he : line[ℝ, t.points i, t.points j] = line[ℝ, t.points i, d i] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) hp
      (vertNe t hij)
  have hdi : d i ∈ line[ℝ, t.points i, t.points j] := by
    rw [he]
    exact right_mem_affineSpan_pair _ _ _
  have hside : d i ∈ line[ℝ, t.points (i + 1), t.points (i + 2)] :=
    (hd i).1.mem_affineSpan
  have hcases : j = i + 1 ∨ j = i + 2 := by
    rcases idx_cases i j with hj | hj | hj
    · exact absurd hj.symm hij
    · exact Or.inl hj
    · exact Or.inr hj
  rcases hcases with rfl | rfl
  · have hcon : d i = t.points (i + 1) :=
      sideLineMeet t (idx_add2_ne i).symm hdi hside
    exact (hd i).2.1 hcon
  · rw [AffineSubspace.affineSpan_pair_comm] at hside
    have hcon : d i = t.points (i + 2) :=
      sideLineMeet t (idx_add1_ne i).symm hdi hside
    exact (hd i).2.2 hcon

private theorem cevianLineNePair {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (hd : ∀ i, Sbtw ℝ (t.points (i + 1)) (d i) (t.points (i + 2)))
    (r : Fin 3 → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)) :
    Pairwise (fun i j =>
      ¬ (line[ℝ, t.points i, d i]).Parallel (line[ℝ, t.points j, d j])) := by
  intro i j hij
  exact cevianLineNe t d hd r hr hdr i j hij

private theorem cevDirIndepSucc {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (r : Fin 3 → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i))
    (i : Fin 3) :
    ∀ a b : ℝ, a • (d i -ᵥ t.points i) + b • (d (i + 1) -ᵥ t.points (i + 1)) = 0 →
      a = 0 ∧ b = 0 := by
  have hw0 := wExp t d r hdr i
  have hDj := dSuccVSub t d r hdr i
  have hv2 : d (i + 1) -ᵥ t.points (i + 1)
      = (1 - r (i + 1)) • (t.points (i + 2) -ᵥ t.points i)
        - (t.points (i + 1) -ᵥ t.points i) := by
    have hsub : d (i + 1) -ᵥ t.points (i + 1)
        = (d (i + 1) -ᵥ t.points i) - (t.points (i + 1) -ᵥ t.points i) :=
      (vsub_sub_vsub_cancel_right _ _ _).symm
    rw [hsub, hDj]
  intro a b hab
  have hUV : (a * (1 - r i) - b) • (t.points (i + 1) -ᵥ t.points i)
      + (a * (r i) + b * (1 - r (i + 1))) • (t.points (i + 2) -ᵥ t.points i) = 0 := by
    have e : (a * (1 - r i) - b) • (t.points (i + 1) -ᵥ t.points i)
        + (a * (r i) + b * (1 - r (i + 1))) • (t.points (i + 2) -ᵥ t.points i)
        = a • ((1 - r i) • (t.points (i + 1) -ᵥ t.points i)
          + (r i) • (t.points (i + 2) -ᵥ t.points i))
          + b • ((1 - r (i + 1)) • (t.points (i + 2) -ᵥ t.points i)
            - (t.points (i + 1) -ᵥ t.points i)) := by
      module
    rw [e, ← hw0, ← hv2]
    exact hab
  obtain ⟨hS, hT⟩ := sideIndep t i _ _ hUV
  have hpos : (0 : ℝ) < r i + (1 - r i) * (1 - r (i + 1)) :=
    add_pos (hr i).1 (mul_pos (sub_pos.mpr (hr i).2) (sub_pos.mpr (hr (i + 1)).2))
  have hC : a * (r i + (1 - r i) * (1 - r (i + 1))) = 0 := by
    linear_combination hT + (1 - r (i + 1)) * hS
  have ha0 : a = 0 := (mul_eq_zero.mp hC).resolve_right hpos.ne'
  have hb0 : b = 0 := by
    rw [ha0] at hS
    simpa using hS
  exact ⟨ha0, hb0⟩

private theorem cevDirIndepPred {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (r : Fin 3 → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i))
    (i : Fin 3) :
    ∀ a b : ℝ, a • (d i -ᵥ t.points i) + b • (d (i + 2) -ᵥ t.points (i + 2)) = 0 →
      a = 0 ∧ b = 0 := by
  have hw0 := wExp t d r hdr i
  have hDj := dPredVSub t d r hdr i
  have hv2 : d (i + 2) -ᵥ t.points (i + 2)
      = (r (i + 2)) • (t.points (i + 1) -ᵥ t.points i)
        - (t.points (i + 2) -ᵥ t.points i) := by
    have hsub : d (i + 2) -ᵥ t.points (i + 2)
        = (d (i + 2) -ᵥ t.points i) - (t.points (i + 2) -ᵥ t.points i) :=
      (vsub_sub_vsub_cancel_right _ _ _).symm
    rw [hsub, hDj]
  intro a b hab
  have hUV : (a * (1 - r i) + b * (r (i + 2))) • (t.points (i + 1) -ᵥ t.points i)
      + (a * (r i) - b) • (t.points (i + 2) -ᵥ t.points i) = 0 := by
    have e : (a * (1 - r i) + b * (r (i + 2))) • (t.points (i + 1) -ᵥ t.points i)
        + (a * (r i) - b) • (t.points (i + 2) -ᵥ t.points i)
        = a • ((1 - r i) • (t.points (i + 1) -ᵥ t.points i)
          + (r i) • (t.points (i + 2) -ᵥ t.points i))
          + b • ((r (i + 2)) • (t.points (i + 1) -ᵥ t.points i)
            - (t.points (i + 2) -ᵥ t.points i)) := by
      module
    rw [e, ← hw0, ← hv2]
    exact hab
  obtain ⟨hS, hT⟩ := sideIndep t i _ _ hUV
  have hpos : (0 : ℝ) < (1 - r i) + r i * r (i + 2) :=
    add_pos (sub_pos.mpr (hr i).2) (mul_pos (hr i).1 (hr (i + 2)).1)
  have hC : a * ((1 - r i) + r i * r (i + 2)) = 0 := by
    linear_combination hS + (r (i + 2)) * hT
  have ha0 : a = 0 := (mul_eq_zero.mp hC).resolve_right hpos.ne'
  have hb0 : b = 0 := by
    rw [ha0] at hT
    simpa using hT
  exact ⟨ha0, hb0⟩

private theorem lineMeetUnique {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (r : Fin 3 → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i))
    {i j : Fin 3} (hij : i ≠ j) {q q' : P}
    (hqi : q ∈ line[ℝ, t.points i, d i]) (hqj : q ∈ line[ℝ, t.points j, d j])
    (hq'i : q' ∈ line[ℝ, t.points i, d i]) (hq'j : q' ∈ line[ℝ, t.points j, d j]) :
    q = q' := by
  have hdir1 : q -ᵥ q' ∈ (line[ℝ, t.points i, d i]).direction :=
    (AffineSubspace.vsub_right_mem_direction_iff_mem hq'i q).mpr hqi
  have hdir2 : q -ᵥ q' ∈ (line[ℝ, t.points j, d j]).direction :=
    (AffineSubspace.vsub_right_mem_direction_iff_mem hq'j q).mpr hqj
  rw [direction_affineSpan] at hdir1 hdir2
  obtain ⟨a, ha⟩ := mem_vectorSpan_pair_rev.mp hdir1
  obtain ⟨b, hb⟩ := mem_vectorSpan_pair_rev.mp hdir2
  have hsum : a • (d i -ᵥ t.points i) + (-b) • (d j -ᵥ t.points j) = 0 := by
    have e : a • (d i -ᵥ t.points i) + (-b) • (d j -ᵥ t.points j)
        = (a • (d i -ᵥ t.points i)) - (b • (d j -ᵥ t.points j)) := by
      module
    rw [e, ha, hb, sub_self]
  have hcases : j = i + 1 ∨ j = i + 2 := by
    rcases idx_cases i j with hj | hj | hj
    · exact absurd hj.symm hij
    · exact Or.inl hj
    · exact Or.inr hj
  have ha0 : a = 0 := by
    rcases hcases with rfl | rfl
    · exact (cevDirIndepSucc t d r hr hdr i a (-b) hsum).1
    · exact (cevDirIndepPred t d r hr hdr i a (-b) hsum).1
  have hzero : q -ᵥ q' = 0 := by
    rw [← ha, ha0, zero_smul]
  exact vsub_eq_zero_iff_eq.mp hzero

private theorem cevianMemClosed {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (r : Fin 3 → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i))
    (i : Fin 3) (q : P) (hq : Wbtw ℝ (t.points i) q (d i)) : q ∈ t.closedInterior := by
  obtain ⟨tt, htt, hqeq⟩ := hq
  have hAi : Finset.univ.affineCombination ℝ t.points (Pi.single i (1 : ℝ)) = t.points i := by
    simp
  have hDi : Finset.univ.affineCombination ℝ t.points
      (Finset.affineCombinationLineMapWeights (i + 1) (i + 2) (r i)) = d i := by
    rw [hdr i]
    simp
  have hqC : q = Finset.univ.affineCombination ℝ t.points (AffineMap.lineMap (Pi.single i (1 : ℝ))
      (Finset.affineCombinationLineMapWeights (i + 1) (i + 2) (r i)) tt) := by
    rw [← hqeq, ← hAi, ← hDi, Finset.lineMap_affineCombination]
  have hsumAi : ∑ j, Pi.single i (1 : ℝ) j = 1 := Fintype.sum_pi_single' i (1 : ℝ)
  have hsumDi : ∑ j, Finset.affineCombinationLineMapWeights (i + 1) (i + 2) (r i) j = 1 := by
    simp
  have hsum : ∑ j, AffineMap.lineMap (Pi.single i (1 : ℝ))
      (Finset.affineCombinationLineMapWeights (i + 1) (i + 2) (r i)) tt j = 1 := by
    simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumAi, hsumDi]
    ring
  have hmem : ∀ j, AffineMap.lineMap (Pi.single i (1 : ℝ))
      (Finset.affineCombinationLineMapWeights (i + 1) (i + 2) (r i)) tt j
      ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    have hwAi : (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases hij : j = i
      · rw [hij, Pi.single_eq_same]
        exact ⟨zero_le_one, le_refl 1⟩
      · rw [Pi.single_eq_of_ne hij]
        exact ⟨le_refl 0, zero_le_one⟩
    have hwDi : Finset.affineCombinationLineMapWeights (i + 1) (i + 2) (r i) j
        ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases hj1 : j = i + 1
      · rw [hj1, Finset.affineCombinationLineMapWeights_apply_left (idx_add12_ne i) _]
        exact ⟨sub_nonneg.mpr (hr i).2.le, sub_le_self _ (hr i).1.le⟩
      · by_cases hj2 : j = i + 2
        · rw [hj2, Finset.affineCombinationLineMapWeights_apply_right (idx_add12_ne i) _]
          exact ⟨(hr i).1.le, (hr i).2.le⟩
        · rw [Finset.affineCombinationLineMapWeights_apply_of_ne hj1 hj2 _]
          exact ⟨le_refl 0, zero_le_one⟩
    rw [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    obtain ⟨ha0, ha1⟩ := hwAi
    obtain ⟨hb0, hb1⟩ := hwDi
    obtain ⟨ht0, ht1⟩ := htt
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) ha0) (mul_nonneg ht0 hb0), ?_⟩
    have hle : (1 - tt) * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j
          + tt * Finset.affineCombinationLineMapWeights (i + 1) (i + 2) (r i) j
        ≤ (1 - tt) * 1 + tt * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left ha1 (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left hb1 ht0)
    have h1 : (1 - tt) * (1 : ℝ) + tt * 1 = 1 := by ring
    rw [h1] at hle
    exact hle
  rw [hqC]
  exact (Affine.Simplex.affineCombination_mem_closedInterior_iff hsum).mpr hmem

/-- **Trigonometric form of Ceva's theorem, with no dimension hypothesis.** In a real
Euclidean affine space, let `t` be a nondegenerate triangle and let each `d i` lie strictly
between `t.points (i + 1)` and `t.points (i + 2)`. The three cevian segments have a common
point if and only if the products of the sines of the two cyclic triples of angles are
equal, with the same angle ranges, sine positivity, quotient form, closed-triangle
membership, pairwise meeting and nonparallelism conclusions as
`MathlibExt.Geometry.TrigonometricCevaWanted.trigonometric_ceva`. No hypothesis on
`Module.finrank ℝ V` is needed. -/
public theorem trigonometric_ceva_of_sbtw
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (hd : ∀ i, Sbtw ℝ (t.points (i + 1)) (d i) (t.points (i + 2))) :
    let α (i : Fin 3) := ∠ (t.points (i + 2)) (t.points i) (d i)
    let β (i : Fin 3) := ∠ (t.points (i + 1)) (t.points i) (d i)
    (∀ i, α i ∈ Set.Ioo 0 Real.pi ∧ β i ∈ Set.Ioo 0 Real.pi ∧
      0 < Real.sin (α i) ∧ 0 < Real.sin (β i)) ∧
    ((∃ q : P, ∀ i, Wbtw ℝ (t.points i) q (d i)) ↔
      ∏ i, Real.sin (α i) = ∏ i, Real.sin (β i)) ∧
    ((∏ i, Real.sin (α i) = ∏ i, Real.sin (β i)) ↔
      ∏ i, Real.sin (α i) / Real.sin (β i) = 1) ∧
    (∀ (i : Fin 3) (q : P), Wbtw ℝ (t.points i) q (d i) →
      q ∈ t.closedInterior) ∧
    Pairwise (fun i j => ∃ q : P,
      Wbtw ℝ (t.points i) q (d i) ∧ Wbtw ℝ (t.points j) q (d j)) ∧
    Pairwise (fun i j =>
      ¬ (line[ℝ, t.points i, d i]).Parallel (line[ℝ, t.points j, d j]))
    := by
  choose r hr hdr using fun i => sideParam t d hd i
  have hAng : ∀ i, ∠ (t.points (i + 2)) (t.points i) (d i) ∈ Set.Ioo 0 Real.pi ∧
      ∠ (t.points (i + 1)) (t.points i) (d i) ∈ Set.Ioo 0 Real.pi ∧
      0 < Real.sin (∠ (t.points (i + 2)) (t.points i) (d i)) ∧
      0 < Real.sin (∠ (t.points (i + 1)) (t.points i) (d i)) :=
    fun i => angleMem t d r hr hdr i
  have hMeet := cevianMeet t d r hr hdr
  have hNe := cevianLineNePair t d hd r hr hdr
  have hNorm := normProdEq t
  have hProdEq : (∏ i, r i) * ((∏ i, ‖t.points (i + 2) -ᵥ t.points i‖)
      * ∏ i, Real.sin (∠ (t.points (i + 2)) (t.points i) (d i)))
      = (∏ i, (1 - r i)) * ((∏ i, ‖t.points (i + 1) -ᵥ t.points i‖)
        * ∏ i, Real.sin (∠ (t.points (i + 1)) (t.points i) (d i))) := by
    have h : (∏ i, (r i) * (‖t.points (i + 2) -ᵥ t.points i‖
        * Real.sin (∠ (t.points (i + 2)) (t.points i) (d i))))
        = ∏ i, ((1 - r i) * (‖t.points (i + 1) -ᵥ t.points i‖
          * Real.sin (∠ (t.points (i + 1)) (t.points i) (d i)))) :=
      Finset.prod_congr rfl (fun i _ => sineEq t d r hr hdr i)
    simpa [Finset.prod_mul_distrib, mul_assoc] using h
  have hFwd : (∃ q : P, ∀ i, Wbtw ℝ (t.points i) q (d i)) →
      ∏ i, Real.sin (∠ (t.points (i + 2)) (t.points i) (d i))
        = ∏ i, Real.sin (∠ (t.points (i + 1)) (t.points i) (d i)) := by
    rintro ⟨q, hq⟩
    have hmem : ∀ i, q ∈ line[ℝ, t.points i,
        AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)] := by
      intro i
      rw [← hdr i]
      exact (hq i).mem_affineSpan
    have hCeva := Affine.Triangle.prod_eq_prod_one_sub_of_mem_line_point_lineMap hmem
    have hXne : ∏ i, (1 - r i) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun i _ => sub_ne_zero.mpr (hr i).2.ne')
    have hYne : ∏ i, ‖t.points (i + 1) -ᵥ t.points i‖ ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => norm_ne_zero_iff.mpr
        (vsub_ne_zero.mpr (vertNe t (idx_add1_ne i))))
    rw [hCeva, ← hNorm] at hProdEq
    have hCan : ((∏ i, (1 - r i)) * ∏ i, ‖t.points (i + 1) -ᵥ t.points i‖)
        * ∏ i, Real.sin (∠ (t.points (i + 2)) (t.points i) (d i))
        = ((∏ i, (1 - r i)) * ∏ i, ‖t.points (i + 1) -ᵥ t.points i‖)
        * ∏ i, Real.sin (∠ (t.points (i + 1)) (t.points i) (d i)) := by
      rw [mul_assoc, mul_assoc]
      exact hProdEq
    exact mul_left_cancel₀ (mul_ne_zero hXne hYne) hCan
  have hBwd : (∏ i, Real.sin (∠ (t.points (i + 2)) (t.points i) (d i))
        = ∏ i, Real.sin (∠ (t.points (i + 1)) (t.points i) (d i))) →
      ∃ q : P, ∀ i, Wbtw ℝ (t.points i) q (d i) := by
    intro hSeq
    have hVne : ∏ i, ‖t.points (i + 2) -ᵥ t.points i‖ ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => norm_ne_zero_iff.mpr
        (vsub_ne_zero.mpr (vertNe t (idx_add2_ne i))))
    have hAne : ∏ i, Real.sin (∠ (t.points (i + 2)) (t.points i) (d i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => ((hAng i).2.2.1).ne')
    have hK : (∏ i, ‖t.points (i + 1) -ᵥ t.points i‖)
          * ∏ i, Real.sin (∠ (t.points (i + 1)) (t.points i) (d i))
        = (∏ i, ‖t.points (i + 2) -ᵥ t.points i‖)
          * ∏ i, Real.sin (∠ (t.points (i + 2)) (t.points i) (d i)) := by
      rw [hNorm, hSeq]
    rw [hK] at hProdEq
    have hProd : ∏ i, r i = ∏ i, (1 - r i) :=
      mul_right_cancel₀ (mul_ne_zero hVne hAne) hProdEq
    have hr0 : ∀ i, r i ≠ 0 := fun i => (hr i).1.ne'
    have hr1 : ∀ i, r i ≠ 1 := fun i => (hr i).2.ne
    obtain ⟨q, hq⟩ | hPar := Affine.Triangle.ceva_converse_of_prod_eq t r hr0 hr1 hProd
    · have hqi : ∀ i, q ∈ line[ℝ, t.points i, d i] := by
        intro i
        rw [hdr i]
        exact hq i
      obtain ⟨q01, h01a, h01b⟩ := hMeet (by decide : (0 : Fin 3) ≠ 1)
      obtain ⟨q12, h12a, h12b⟩ := hMeet (by decide : (1 : Fin 3) ≠ 2)
      have hq01eq : q = q01 := lineMeetUnique t d r hr hdr (by decide : (0 : Fin 3) ≠ 1)
        (hqi 0) (hqi 1) (h01a.mem_affineSpan) (h01b.mem_affineSpan)
      have hq12eq : q = q12 := lineMeetUnique t d r hr hdr (by decide : (1 : Fin 3) ≠ 2)
        (hqi 1) (hqi 2) (h12a.mem_affineSpan) (h12b.mem_affineSpan)
      refine ⟨q, fun i => ?_⟩
      fin_cases i
      · rw [hq01eq]
        exact h01a
      · rw [hq01eq]
        exact h01b
      · rw [hq12eq]
        exact h12b
    · have hPar0 : (line[ℝ, t.points 0, d 0]).Parallel
          (line[ℝ, t.points 1, d 1]) := by
        rw [hdr 0, hdr 1]
        exact hPar (by decide : (0 : Fin 3) ≠ 1)
      exact absurd hPar0 (hNe (by decide : (0 : Fin 3) ≠ 1))
  have hC : (∏ i, Real.sin (∠ (t.points (i + 2)) (t.points i) (d i))
        = ∏ i, Real.sin (∠ (t.points (i + 1)) (t.points i) (d i))) ↔
      ∏ i, Real.sin (∠ (t.points (i + 2)) (t.points i) (d i))
        / Real.sin (∠ (t.points (i + 1)) (t.points i) (d i)) = 1 := by
    have hBne : ∏ i, Real.sin (∠ (t.points (i + 1)) (t.points i) (d i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => ((hAng i).2.2.2).ne')
    rw [Finset.prod_div_distrib, div_eq_one_iff_eq hBne]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => hAng i
  · exact ⟨hFwd, hBwd⟩
  · exact hC
  · exact fun i q hq => cevianMemClosed t d r hr hdr i q hq
  · exact hMeet
  · exact hNe

/-- **Trigonometric form of Ceva's theorem.** In a two-dimensional real Euclidean affine
space, let `t` be a nondegenerate triangle and let each `d i` lie strictly between
`t.points (i + 1)` and `t.points (i + 2)`. Its three cevian segments have a common point
if and only if the products of the sines of the two cyclic triples of angles are equal.
With `A = t.points 0`, `B = t.points 1`, `C = t.points 2`, and
`D = d 0`, `E = d 1`, `F = d 2`, these triples are `CAD`, `ABE`, `BCF` and
`BAD`, `CBE`, `ACF`, respectively; the middle point is the angle's vertex.

All six angles belong to `(0, π)` and have positive sines. The sine identity is equivalent
to the product of the three corresponding sine quotients being one. Every cevian segment
lies in the closed triangle, any two distinct cevians meet within their segments, and their
lines are not parallel.

Sources: Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006,
Fact 5.1.2, p. 42, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>;
Roger A. Johnson, *Modern Geometry* (1929), §216, p. 147,
<https://archive.org/details/bwb_P9-AFM-481>; Alexander Bogomolny,
*Trigonometric Form of Ceva's Theorem*, accessed 2026-11-30,
<https://www.cut-the-knot.org/triangle/TrigCeva.shtml>. -/
public theorem trigonometric_ceva
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    (hdim : Module.finrank ℝ V = 2)
    (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (hd : ∀ i, Sbtw ℝ (t.points (i + 1)) (d i) (t.points (i + 2))) :
    let α (i : Fin 3) := ∠ (t.points (i + 2)) (t.points i) (d i)
    let β (i : Fin 3) := ∠ (t.points (i + 1)) (t.points i) (d i)
    (∀ i, α i ∈ Set.Ioo 0 Real.pi ∧ β i ∈ Set.Ioo 0 Real.pi ∧
      0 < Real.sin (α i) ∧ 0 < Real.sin (β i)) ∧
    ((∃ q : P, ∀ i, Wbtw ℝ (t.points i) q (d i)) ↔
      ∏ i, Real.sin (α i) = ∏ i, Real.sin (β i)) ∧
    ((∏ i, Real.sin (α i) = ∏ i, Real.sin (β i)) ↔
      ∏ i, Real.sin (α i) / Real.sin (β i) = 1) ∧
    (∀ (i : Fin 3) (q : P), Wbtw ℝ (t.points i) q (d i) →
      q ∈ t.closedInterior) ∧
    Pairwise (fun i j => ∃ q : P,
      Wbtw ℝ (t.points i) q (d i) ∧ Wbtw ℝ (t.points j) q (d j)) ∧
    Pairwise (fun i j =>
      ¬ (line[ℝ, t.points i, d i]).Parallel (line[ℝ, t.points j, d j]))
    := by
  exact trigonometric_ceva_of_sbtw t d hd

end MathlibExt.Geometry.TrigonometricCevaWanted
