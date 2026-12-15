/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
public import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Normalized four-lineage two-epoch coalescence image

This module proves the exact normalized coalescence image for four lineages and two epochs.

Source: Z. Rosen, A. Bhaskar, S. Roch and Y. S. Song, *Geometry of the sample frequency
spectrum and the perils of demographic inference*, Genetics 210 (2018), 665–682,
doi:10.1534/genetics.118.300733.
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra

open Finset Set Topology

private abbrev V3 := Fin 3 → ℝ

private def massPlane : AffineSubspace ℝ V3 where
  carrier := {v | ∑ i, v i = 1}
  smul_vsub_vadd_mem' := by
    intro c p q r hp hq hr
    change ∑ i, (c • (p - q) + r) i = 1
    change ∑ i, p i = 1 at hp
    change ∑ i, q i = 1 at hq
    change ∑ i, r i = 1 at hr
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    rw [sum_add_distrib, ← Finset.smul_sum, sum_sub_distrib, hp, hq, hr]
    simp

private theorem mem_massPlane {v : V3} : v ∈ massPlane ↔ ∑ i, v i = 1 := Iff.rfl

private def chart (v : V3) : ℝ × ℝ := (3 * v 1 / v 0, 6 * v 2 / v 0)

private def unchart (p : ℝ × ℝ) : V3 :=
  ![6 / (6 + 2 * p.1 + p.2), 2 * p.1 / (6 + 2 * p.1 + p.2),
    p.2 / (6 + 2 * p.1 + p.2)]

private def chartDomain : Set (ℝ × ℝ) := {p | 0 < 6 + 2 * p.1 + p.2}

private def positiveMassPlane : Set massPlane := {v | 0 < (v : V3) 0}

private lemma chart_sum (v : massPlane) (hv : 0 < (v : V3) 0) :
    6 + 2 * (chart v).1 + (chart v).2 = 6 / (v : V3) 0 := by
  have hs := v.property
  change ∑ i, (v : V3) i = 1 at hs
  norm_num [Fin.sum_univ_succ] at hs
  dsimp [chart]
  field_simp [hv.ne']
  linarith

private lemma sum_unchart (p : ℝ × ℝ) (hp : p ∈ chartDomain) : ∑ i, unchart p i = 1 := by
  have hd : 6 + 2 * p.1 + p.2 ≠ 0 := ne_of_gt hp
  norm_num [unchart, Fin.sum_univ_succ]
  field_simp [hd]
  ring

private lemma unchart_zero_pos (p : ℝ × ℝ) (hp : p ∈ chartDomain) : 0 < unchart p 0 := by
  have hd : 0 < 6 + 2 * p.1 + p.2 := hp
  simpa only [unchart, Matrix.cons_val_zero] using
    div_pos (show (0 : ℝ) < 6 by norm_num) hd

private def chartEquiv : positiveMassPlane ≃ chartDomain where
  toFun v := ⟨chart v.1, by
    change 0 < 6 + 2 * (chart v.1).1 + (chart v.1).2
    rw [chart_sum v.1 v.2]
    exact div_pos (by norm_num) v.2⟩
  invFun p := ⟨⟨unchart p.1, sum_unchart p.1 p.2⟩, unchart_zero_pos p.1 p.2⟩
  left_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    have hs := chart_sum v.1 v.2
    have h0 := v.2
    change 0 < (v.1 : V3) 0 at h0
    fin_cases i
    · norm_num [unchart]
      rw [hs]
      field_simp [h0.ne']
    · norm_num [unchart]
      rw [hs]
      norm_num [chart]
      field_simp [h0.ne']
      ring
    · norm_num [unchart]
      rw [hs]
      norm_num [chart]
      field_simp [h0.ne']
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · have hd : 6 + 2 * p.1.1 + p.1.2 ≠ 0 := ne_of_gt p.2
      norm_num [chart, unchart]
      field_simp [hd]
      ring
    · have hd : 6 + 2 * p.1.1 + p.1.2 ≠ 0 := ne_of_gt p.2
      norm_num [chart, unchart]
      field_simp [hd]

private lemma continuous_chart : Continuous fun v : positiveMassPlane => chart (v.1 : V3) := by
  have hc (i : Fin 3) : Continuous fun v : positiveMassPlane => (v.1 : V3) i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
  rw [continuous_iff_continuousAt]
  intro v
  apply ContinuousAt.prodMk
  · change ContinuousAt (fun w : positiveMassPlane => 3 * (w.1 : V3) 1 / (w.1 : V3) 0) v
    exact ((continuous_const.mul (hc 1)).div (hc 0)
      (fun w => (show 0 < (w.1 : V3) 0 from w.2).ne')).continuousAt
  · change ContinuousAt (fun w : positiveMassPlane => 6 * (w.1 : V3) 2 / (w.1 : V3) 0) v
    exact ((continuous_const.mul (hc 2)).div (hc 0)
      (fun w => (show 0 < (w.1 : V3) 0 from w.2).ne')).continuousAt

private lemma continuous_unchart : Continuous fun p : chartDomain => unchart p.1 := by
  have h1 : Continuous fun p : chartDomain => p.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have h2 : Continuous fun p : chartDomain => p.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hd : Continuous fun p : chartDomain => 6 + 2 * p.1.1 + p.1.2 :=
    (continuous_const.add (continuous_const.mul h1)).add h2
  have hne (p : chartDomain) : 6 + 2 * p.1.1 + p.1.2 ≠ 0 :=
    (show 0 < 6 + 2 * p.1.1 + p.1.2 from p.2).ne'
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous fun p : chartDomain => 6 / (6 + 2 * p.1.1 + p.1.2)
    exact continuous_const.div hd hne
  · change Continuous fun p : chartDomain => 2 * p.1.1 / (6 + 2 * p.1.1 + p.1.2)
    exact (continuous_const.mul h1).div hd hne
  · change Continuous fun p : chartDomain => p.1.2 / (6 + 2 * p.1.1 + p.1.2)
    exact h2.div hd hne

private theorem image_interior_subtype_of_open {X : Type*} [TopologicalSpace X]
    {U S : Set X} (hU : IsOpen U) (hSU : S ⊆ U) :
    ((↑) : U → X) '' interior (((↑) : U → X) ⁻¹' S) = interior S := by
  apply Set.Subset.antisymm
  · have h := hU.isOpenEmbedding_subtypeVal.isOpenMap.image_interior_subset
      (((↑) : U → X) ⁻¹' S)
    rw [(Set.image_preimage_eq_iff.mpr fun x hx => ⟨⟨x, hSU hx⟩, rfl⟩)] at h
    exact h
  · intro x hx
    have hxU : x ∈ U := hSU (interior_subset hx)
    refine ⟨⟨x, hxU⟩, preimage_interior_subset_interior_preimage continuous_subtype_val hx, rfl⟩

private lemma isOpen_positiveMassPlane : IsOpen positiveMassPlane := by
  apply isOpen_lt continuous_const
  exact (continuous_apply (0 : Fin 3)).comp continuous_subtype_val

private lemma isOpen_chartDomain : IsOpen chartDomain := by
  change IsOpen {p : ℝ × ℝ | 0 < 6 + 2 * p.1 + p.2}
  apply isOpen_lt continuous_const
  exact (continuous_const.add (continuous_const.mul continuous_fst)).add continuous_snd

private def chartHomeomorph : positiveMassPlane ≃ₜ chartDomain :=
  Homeomorph.mk chartEquiv (by
    change Continuous fun v : positiveMassPlane =>
      (⟨chart (v.1 : V3), chartEquiv.toFun v |>.property⟩ : chartDomain)
    exact continuous_chart.subtype_mk _)
    (by
      change Continuous fun p : chartDomain =>
        (⟨⟨unchart p.1, chartEquiv.invFun p |>.1.property⟩,
          chartEquiv.invFun p |>.property⟩ : positiveMassPlane)
      exact (continuous_unchart.subtype_mk _).subtype_mk _)

private theorem chart_image_interior (S : Set massPlane) (hS : S ⊆ positiveMassPlane) :
    (fun v : massPlane => chart (v : V3)) '' interior S =
      interior ((fun v : massPlane => chart (v : V3)) '' S) := by
  let pS : Set positiveMassPlane := ((↑) : positiveMassPlane → massPlane) ⁻¹' S
  let dS : Set chartDomain := chartHomeomorph '' pS
  have hInt : ((↑) : positiveMassPlane → massPlane) ⁻¹' interior S = interior pS := by
    simpa [pS] using IsOpenMap.preimage_interior_eq_interior_preimage
      isOpen_positiveMassPlane.isOpenEmbedding_subtypeVal.isOpenMap continuous_subtype_val S
  have hdS : ((↑) : chartDomain → ℝ × ℝ) '' dS =
      (fun v : massPlane => chart (v : V3)) '' S := by
    ext q
    constructor
    · rintro ⟨d, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p.1, hp, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      let p : positiveMassPlane := ⟨v, hS hv⟩
      exact ⟨chartHomeomorph p, ⟨p, hv, rfl⟩, rfl⟩
  calc
    (fun v : massPlane => chart (v : V3)) '' interior S =
        ((↑) : chartDomain → ℝ × ℝ) ''
          chartHomeomorph '' interior pS := by
            ext q
            constructor
            · rintro ⟨v, hv, rfl⟩
              have hvp : v ∈ positiveMassPlane := hS (interior_subset hv)
              let p : positiveMassPlane := ⟨v, hvp⟩
              have hp : p ∈ interior pS := by
                rw [← hInt]
                exact hv
              exact ⟨chartHomeomorph p, ⟨p, hp, rfl⟩, rfl⟩
            · rintro ⟨d, ⟨p, hp, rfl⟩, rfl⟩
              refine ⟨p.1, ?_, rfl⟩
              change p ∈ ((↑) : positiveMassPlane → massPlane) ⁻¹' interior S
              rw [hInt]
              exact hp
    _ = ((↑) : chartDomain → ℝ × ℝ) '' interior dS := by
      simpa [dS] using congrArg (fun T => ((↑) : chartDomain → ℝ × ℝ) '' T)
        (chartHomeomorph.image_interior pS)
    _ = interior (((↑) : chartDomain → ℝ × ℝ) '' dS) := by
      have hsub : ((↑) : chartDomain → ℝ × ℝ) '' dS ⊆ chartDomain := by
        rintro _ ⟨d, _, rfl⟩
        exact d.property
      have h := image_interior_subtype_of_open isOpen_chartDomain hsub
      simpa only [Set.preimage_image_eq _ Subtype.val_injective] using h
    _ = interior ((fun v : massPlane => chart (v : V3)) '' S) := by rw [hdS]

private theorem chart_mem_convexHull {G : Set V3} (hpos : ∀ v ∈ G, 0 < v 0)
    {z : V3} (hz : z ∈ convexHull ℝ G) (hz0 : 0 < z 0) :
    chart z ∈ convexHull ℝ (chart '' G) := by
  classical
  rw [mem_convexHull_iff_exists_fintype] at hz
  obtain ⟨ι, inst, w, v, hw0, hw1, hv, hcomb⟩ := hz
  let u (i : ι) := w i * v i 0 / z 0
  have hv0 (i : ι) : v i 0 ≠ 0 := (hpos (v i) (hv i)).ne'
  have hcoord (j : Fin 3) : ∑ i, w i * v i j = z j := by
    have h := congrFun hcomb j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  have hu0 (i : ι) : 0 ≤ u i := div_nonneg (mul_nonneg (hw0 i) (hpos (v i) (hv i)).le) hz0.le
  have hu1 : ∑ i, u i = 1 := by
    simp only [u, ← Finset.sum_div]
    rw [hcoord 0, div_self hz0.ne']
  refine mem_convexHull_of_exists_fintype u (fun i => chart (v i)) hu0 hu1
    (fun i => ⟨v i, hv i, rfl⟩) ?_
  apply Prod.ext
  · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
    calc
      ∑ i, u i * (chart (v i)).1 = ∑ i, (3 / z 0) * (w i * v i 1) := by
        apply sum_congr rfl
        intro i _
        dsimp [u, chart]
        field_simp [hv0 i, hz0.ne']
      _ = 3 / z 0 * ∑ i, w i * v i 1 := by rw [Finset.mul_sum]
      _ = (chart z).1 := by
        rw [hcoord 1]
        dsimp [chart]
        field_simp [hz0.ne']
  · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
    calc
      ∑ i, u i * (chart (v i)).2 = ∑ i, (6 / z 0) * (w i * v i 2) := by
        apply sum_congr rfl
        intro i _
        dsimp [u, chart]
        field_simp [hv0 i, hz0.ne']
      _ = 6 / z 0 * ∑ i, w i * v i 2 := by rw [Finset.mul_sum]
      _ = (chart z).2 := by
        rw [hcoord 2]
        dsimp [chart]
        field_simp [hz0.ne']

private theorem mem_chart_convexHull {G : Set V3} (hmass : ∀ v ∈ G, ∑ i, v i = 1)
    (hpos : ∀ v ∈ G, 0 < v 0) {q : ℝ × ℝ} (hq : q ∈ convexHull ℝ (chart '' G)) :
    q ∈ chart '' convexHull ℝ G := by
  classical
  rw [mem_convexHull_iff_exists_fintype] at hq
  obtain ⟨ι, inst, u, p, hu0, hu1, hp, hcomb⟩ := hq
  choose v hvG hpv using hp
  let D (i : ι) := 6 + 2 * (p i).1 + (p i).2
  have hD (i : ι) : D i = 6 / v i 0 := by
    dsimp [D]
    rw [← hpv i]
    exact chart_sum ⟨v i, hmass (v i) (hvG i)⟩ (hpos (v i) (hvG i))
  have hDpos (i : ι) : 0 < D i := by rw [hD]; exact div_pos (by norm_num) (hpos (v i) (hvG i))
  let T := ∑ i, u i * D i
  have hupos : ∃ i, 0 < u i := by
    by_contra! h
    have : ∑ i, u i ≤ 0 := sum_nonpos fun i _ => h i
    linarith [hu1]
  obtain ⟨i0, hi0⟩ := hupos
  have hT : 0 < T := by
    apply sum_pos' (fun i _ => mul_nonneg (hu0 i) (hDpos i).le)
    exact ⟨i0, mem_univ _, mul_pos hi0 (hDpos i0)⟩
  let w (i : ι) := u i * D i / T
  have hw0 (i : ι) : 0 ≤ w i := div_nonneg (mul_nonneg (hu0 i) (hDpos i).le) hT.le
  have hw1 : ∑ i, w i = 1 := by
    simp only [w, ← Finset.sum_div, T, div_self hT.ne']
  let z : V3 := ∑ i, w i • v i
  have hz : z ∈ convexHull ℝ G := mem_convexHull_of_exists_fintype w v hw0 hw1 hvG rfl
  have hq1 : ∑ i, u i * (p i).1 = q.1 := by
    have h := congrArg Prod.fst hcomb
    simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] using h
  have hq2 : ∑ i, u i * (p i).2 = q.2 := by
    have h := congrArg Prod.snd hcomb
    simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using h
  have hz0 : z 0 = 6 / T := by
    simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ i, w i * v i 0 = ∑ i, (6 / T) * u i := by
        apply sum_congr rfl
        intro i _
        dsimp [w]
        rw [hD]
        field_simp [(hpos (v i) (hvG i)).ne', hT.ne']
      _ = 6 / T * ∑ i, u i := by rw [Finset.mul_sum]
      _ = 6 / T := by rw [hu1, mul_one]
  have hz1 : z 1 = 2 / T * q.1 := by
    simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ i, w i * v i 1 = ∑ i, (2 / T) * (u i * (p i).1) := by
        apply sum_congr rfl
        intro i _
        dsimp [w]
        rw [hD, ← hpv i]
        dsimp [chart]
        field_simp [(hpos (v i) (hvG i)).ne', hT.ne']
        ring
      _ = 2 / T * ∑ i, u i * (p i).1 := by rw [Finset.mul_sum]
      _ = 2 / T * q.1 := by rw [hq1]
  have hz2 : z 2 = 1 / T * q.2 := by
    simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ i, w i * v i 2 = ∑ i, (1 / T) * (u i * (p i).2) := by
        apply sum_congr rfl
        intro i _
        dsimp [w]
        rw [hD, ← hpv i]
        dsimp [chart]
        field_simp [(hpos (v i) (hvG i)).ne', hT.ne']
      _ = 1 / T * ∑ i, u i * (p i).2 := by rw [Finset.mul_sum]
      _ = 1 / T * q.2 := by rw [hq2]
  refine ⟨z, hz, ?_⟩
  apply Prod.ext
  · dsimp [chart]
    rw [hz0, hz1]
    field_simp [hT.ne']
    ring
  · dsimp [chart]
    rw [hz0, hz2]
    field_simp [hT.ne']

private theorem chart_convexHull {G : Set V3} (hmass : ∀ v ∈ G, ∑ i, v i = 1)
    (hpos : ∀ v ∈ G, 0 < v 0) :
    chart '' convexHull ℝ G = convexHull ℝ (chart '' G) := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz0 : 0 < z 0 := by
      let H : Set V3 := {v | 0 < v 0}
      have hH : Convex ℝ H := by
        intro x hx y hy a b ha hb hab
        change 0 < x 0 at hx
        change 0 < y 0 at hy
        change 0 < (a • x + b • y) 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases ha0 : a = 0
        · subst a
          have hb1 : b = 1 := by linarith
          simpa [hb1] using hy
        · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hx)
            (mul_nonneg hb hy.le)
      exact convexHull_min (fun v hv => hpos v hv) hH hz
    exact chart_mem_convexHull hpos hz hz0
  · exact mem_chart_convexHull hmass hpos

private def momentCurveOne (t : ℝ) : ℝ × ℝ := (t ^ 2, t ^ 5)

private def momentRegionOne : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ^ 5 < p.2 ^ 2}

private theorem momentCurveOne_convexHull_subset {p : ℝ × ℝ}
    (hp : p ∈ convexHull ℝ (momentCurveOne '' Set.Icc 0 1)) :
    0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ^ 5 ≤ p.2 ^ 2 := by
  classical
  rw [mem_convexHull_iff_exists_fintype] at hp
  obtain ⟨ι, inst, w, q, hw0, hw1, hq, hcomb⟩ := hp
  choose t ht hqt using hq
  have hfirst : ∑ i, w i * t i ^ 2 = p.1 := by
    have h := congrArg Prod.fst hcomb
    simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, ← hqt, momentCurveOne] at h
    exact h
  have hsecond : ∑ i, w i * t i ^ 5 = p.2 := by
    have h := congrArg Prod.snd hcomb
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, ← hqt, momentCurveOne] at h
    exact h
  have ht0 (i : ι) : 0 ≤ t i := (ht i).1
  have ht1 (i : ι) : t i ≤ 1 := (ht i).2
  have hp1_nonneg : 0 ≤ p.1 := by
    rw [← hfirst]
    exact sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg (t i))
  have hp1_le : p.1 ≤ 1 := by
    rw [← hfirst, ← hw1]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hw0 i)
      (pow_le_one₀ (ht0 i) (ht1 i))
  have hp2_nonneg : 0 ≤ p.2 := by
    rw [← hsecond]
    exact sum_nonneg fun i _ => mul_nonneg (hw0 i) (pow_nonneg (ht0 i) 5)
  have hp2_le : p.2 ≤ p.1 := by
    rw [← hfirst, ← hsecond]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw0 i)
    exact pow_le_pow_of_le_one (ht0 i) (ht1 i) (by norm_num : 2 ≤ 5)
  have hjensen := (convexOn_rpow (p := (5 / 2 : ℝ)) (by norm_num)).map_sum_le
    (t := (univ : Finset ι)) (w := w) (p := fun i => t i ^ 2)
    (fun i _ => hw0 i) hw1 (fun i _ => sq_nonneg (t i))
  have hrpow (i : ι) : (t i ^ 2) ^ (5 / 2 : ℝ) = t i ^ 5 := by
    rw [← Real.rpow_natCast (t i) 2, ← Real.rpow_mul (ht0 i)]
    norm_num [Real.rpow_natCast]
  have hpow : p.1 ^ (5 / 2 : ℝ) ≤ p.2 := by
    simpa only [smul_eq_mul, hrpow, hfirst, hsecond] using hjensen
  have hrpow_sq : (p.1 ^ (5 / 2 : ℝ)) ^ 2 = p.1 ^ 5 := by
    rw [← Real.rpow_natCast (p.1 ^ (5 / 2 : ℝ)) 2,
      ← Real.rpow_mul hp1_nonneg]
    norm_num [Real.rpow_natCast]
  refine ⟨hp1_nonneg, hp1_le, hp2_nonneg, hp2_le, ?_⟩
  rw [← hrpow_sq]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hp1_nonneg _) hpow 2

private lemma isOpen_momentRegionOne : IsOpen momentRegionOne := by
  change IsOpen {p : ℝ × ℝ |
    0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ^ 5 < p.2 ^ 2}
  simpa only [Set.ofPred_and, Set.inter_assoc, Pi.pow_apply] using
    ((((isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ)) continuous_fst).inter
      (isOpen_lt continuous_fst (continuous_const : Continuous fun _ : ℝ × ℝ => (1 : ℝ)))).inter
      (isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ)) continuous_snd)).inter
      (isOpen_lt continuous_snd continuous_fst)).inter
      (isOpen_lt (continuous_fst.pow 5) (continuous_snd.pow 2))

private theorem momentRegionOne_subset_convexHull :
    momentRegionOne ⊆ convexHull ℝ (momentCurveOne '' Set.Icc 0 1) := by
  intro p hp
  rcases hp with ⟨hx0, hx1, hy0, hyx, hpow⟩
  let s := Real.sqrt p.1
  have hs0 : 0 < s := Real.sqrt_pos.2 hx0
  have hs2 : s ^ 2 = p.1 := Real.sq_sqrt hx0.le
  have hs1 : s < 1 := (Real.sqrt_lt' (by norm_num)).2 (by simpa using hx1)
  have hs5_nonneg : 0 ≤ s ^ 5 := pow_nonneg hs0.le 5
  have hs5_sq : (s ^ 5) ^ 2 = p.1 ^ 5 := by
    calc
      (s ^ 5) ^ 2 = (s ^ 2) ^ 5 := by ring
      _ = p.1 ^ 5 := by rw [hs2]
  have hs5y : s ^ 5 < p.2 := (sq_lt_sq₀ hs5_nonneg hy0.le).mp (by simpa [hs5_sq] using hpow)
  let h (t : ℝ) := (1 - t ^ 5) / (1 - t ^ 2)
  let R := (1 - p.2) / (1 - p.1)
  have hden (t : ℝ) (ht : t ∈ Set.Icc 0 s) : 1 - t ^ 2 ≠ 0 := by
    have ht1 : t < 1 := ht.2.trans_lt hs1
    have ht0 : 0 ≤ t := ht.1
    exact (sub_pos.mpr (pow_lt_one₀ ht0 ht1 (by norm_num))).ne'
  have hcont : ContinuousOn h (Set.Icc 0 s) := by
    change ContinuousOn (fun t : ℝ => (1 - t ^ 5) / (1 - t ^ 2)) (Set.Icc 0 s)
    exact (continuous_const.sub (continuous_id.pow 5)).continuousOn.div
      (continuous_const.sub (continuous_id.pow 2)).continuousOn hden
  have h0R : h 0 < R := by
    have hzero : h 0 = 1 := by norm_num [h]
    rw [hzero]
    dsimp [R]
    rw [lt_div_iff₀ (sub_pos.mpr hx1)]
    linarith
  have hRs : R < h s := by
    dsimp [h, R]
    rw [hs2]
    exact (div_lt_div_iff_of_pos_right (sub_pos.mpr hx1)).2 (by linarith)
  obtain ⟨t, ht, hRt⟩ := intermediate_value_Icc hs0.le hcont ⟨h0R.le, hRs.le⟩
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact (h0R.ne hRt).elim
    · exact ht0
  have hts : t < s := by
    rcases ht.2.eq_or_lt with rfl | hts
    · exact (hRs.ne hRt.symm).elim
    · exact hts
  have ht1 : t < 1 := hts.trans hs1
  have ht2x : t ^ 2 < p.1 := by rw [← hs2]; exact pow_lt_pow_left₀ hts ht0.le (by norm_num)
  let a := (p.1 - t ^ 2) / (1 - t ^ 2)
  let b := 1 - a
  have hden' : 0 < 1 - t ^ 2 := sub_pos.mpr (pow_lt_one₀ ht0.le ht1 (by norm_num))
  have ha : 0 < a := div_pos (sub_pos.mpr ht2x) hden'
  have ha1 : a < 1 := (div_lt_one hden').2 (by linarith)
  have hb : 0 < b := sub_pos.mpr ha1
  have hab : a + b = 1 := by simp [b]
  have hx : a * 1 + b * t ^ 2 = p.1 := by
    dsimp [a, b]
    field_simp [hden'.ne']
    ring
  have hratio : (1 - t ^ 5) / (1 - t ^ 2) = (1 - p.2) / (1 - p.1) := by
    exact hRt
  have hy : a * 1 + b * t ^ 5 = p.2 := by
    dsimp [a, b]
    field_simp [hden'.ne', (sub_pos.mpr hx1).ne'] at hratio ⊢
    nlinarith
  have hOne : momentCurveOne 1 ∈ convexHull ℝ (momentCurveOne '' Set.Icc 0 1) :=
    subset_convexHull ℝ _ ⟨1, by norm_num, rfl⟩
  have hT : momentCurveOne t ∈ convexHull ℝ (momentCurveOne '' Set.Icc 0 1) :=
    subset_convexHull ℝ _ ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩
  have hcombo := (convex_convexHull ℝ _ hOne hT ha.le hb.le hab)
  convert hcombo using 1
  apply Prod.ext
  · simpa [momentCurveOne] using hx.symm
  · simpa [momentCurveOne] using hy.symm

private theorem momentCurveOne_open_interior_nonempty :
    (interior (convexHull ℝ (momentCurveOne '' Set.Ioo 0 1))).Nonempty := by
  let pts : Fin 3 → ℝ × ℝ :=
    ![momentCurveOne (1 / 4), momentCurveOne (1 / 2), momentCurveOne (3 / 4)]
  have hne : pts 0 ≠ pts 1 := by
    intro h
    have := congrArg Prod.fst h
    norm_num [pts, momentCurveOne] at this
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_not_collinear]
    intro hc
    have hline := hc.mem_affineSpan_of_mem_of_ne
      (Set.mem_range_self (0 : Fin 3)) (Set.mem_range_self (1 : Fin 3))
      (Set.mem_range_self (2 : Fin 3)) hne
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hline
    obtain ⟨r, hr⟩ := hline
    have hr1 := congrArg Prod.fst hr
    have hr2 := congrArg Prod.snd hr
    norm_num [pts, momentCurveOne, AffineMap.lineMap_apply] at hr1 hr2
    nlinarith
  have hspanpts : affineSpan ℝ (Set.range pts) = ⊤ :=
    (hind.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by norm_num)
  have hsub : Set.range pts ⊆ momentCurveOne '' Set.Ioo (0 : ℝ) 1 := by
    intro p hp
    obtain ⟨i, rfl⟩ := hp
    fin_cases i
    · exact ⟨1 / 4, by norm_num, rfl⟩
    · exact ⟨1 / 2, by norm_num, rfl⟩
    · exact ⟨3 / 4, by norm_num, rfl⟩
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  apply top_unique
  rw [← hspanpts]
  exact affineSpan_mono ℝ hsub

private theorem interior_convexHull_momentCurveOne_subset :
    interior (convexHull ℝ (momentCurveOne '' Set.Icc 0 1)) ⊆ momentRegionOne := by
  intro p hp
  have hweak := momentCurveOne_convexHull_subset (interior_subset hp)
  have hnhds : convexHull ℝ (momentCurveOne '' Set.Icc 0 1) ∈ 𝓝 p :=
    mem_interior_iff_mem_nhds.mp hp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hpert (dx dy : ℝ) (hd : max |dx| |dy| < ε) :
      (p.1 + dx, p.2 + dy) ∈ convexHull ℝ (momentCurveOne '' Set.Icc 0 1) := by
    apply hball
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hd
  have hhalfLeft : max |ε / 2| |(0 : ℝ)| < ε := by
    rw [abs_of_pos (half_pos hε), abs_zero, max_eq_left (half_pos hε).le]
    linarith
  have hhalfRight : max |(0 : ℝ)| |ε / 2| < ε := by
    rw [abs_zero, abs_of_pos (half_pos hε), max_eq_right (half_pos hε).le]
    linarith
  have hx0 : 0 < p.1 := by
    rcases hweak.1.eq_or_lt with h | h
    · have bad := (momentCurveOne_convexHull_subset
        (hpert (-ε / 2) 0 (by
          have he : -ε / 2 = -(ε / 2) := by ring
          rw [he, abs_neg]
          exact hhalfLeft))).1
      linarith
    · exact h
  have hx1 : p.1 < 1 := by
    rcases hweak.2.1.eq_or_lt with h | h
    · have bad := (momentCurveOne_convexHull_subset
        (hpert (ε / 2) 0 hhalfLeft)).2.1
      linarith
    · exact h
  have hy0 : 0 < p.2 := by
    rcases hweak.2.2.1.eq_or_lt with h | h
    · have bad := (momentCurveOne_convexHull_subset
        (hpert 0 (-ε / 2) (by
          have he : -ε / 2 = -(ε / 2) := by ring
          rw [he, abs_neg]
          exact hhalfRight))).2.2.1
      linarith
    · exact h
  have hyx : p.2 < p.1 := by
    rcases hweak.2.2.2.1.eq_or_lt with h | h
    · have bad := (momentCurveOne_convexHull_subset
        (hpert 0 (ε / 2) hhalfRight)).2.2.2.1
      linarith
    · exact h
  have hpow : p.1 ^ 5 < p.2 ^ 2 := by
    rcases hweak.2.2.2.2.eq_or_lt with h | h
    · let δ := min (ε / 2) (p.2 / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
      have hδy : δ < p.2 := (min_le_right _ _).trans_lt (by linarith)
      have hδmax : max |(0 : ℝ)| |-δ| < ε := by
        rw [abs_zero, abs_neg, abs_of_pos hδ, max_eq_right hδ.le]
        exact hδε
      have bad := (momentCurveOne_convexHull_subset
        (hpert 0 (-δ) hδmax)).2.2.2.2
      dsimp [δ] at hδ hδε hδy bad
      nlinarith
    · exact h
  exact ⟨hx0, hx1, hy0, hyx, hpow⟩

private theorem momentCurveOne_interior :
    interior (convexHull ℝ (momentCurveOne '' Set.Ioo 0 1)) = momentRegionOne := by
  let C := convexHull ℝ (momentCurveOne '' Set.Ioo (0 : ℝ) 1)
  let K := convexHull ℝ (momentCurveOne '' Set.Icc (0 : ℝ) 1)
  have hCK : C ⊆ K := convexHull_mono (Set.image_mono Set.Ioo_subset_Icc_self)
  have hKC : K ⊆ closure C := by
    apply convexHull_min
    · have himage : momentCurveOne '' Set.Icc (0 : ℝ) 1 ⊆
          closure (momentCurveOne '' Set.Ioo 0 1) := by
        rw [← closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)]
        exact image_closure_subset_closure_image
          ((continuous_id.pow 2).prodMk (continuous_id.pow 5))
      exact himage.trans (closure_mono (subset_convexHull ℝ _))
    · exact (convex_convexHull ℝ _).closure
  have hIntClosure : interior (closure C) = interior C :=
    (convex_convexHull ℝ _).interior_closure_eq_interior_of_nonempty_interior
      momentCurveOne_open_interior_nonempty
  apply Set.Subset.antisymm
  · exact (interior_mono hCK).trans interior_convexHull_momentCurveOne_subset
  · intro p hp
    rw [← hIntClosure]
    exact interior_maximal
      (fun q hq => hKC (momentRegionOne_subset_convexHull hq)) isOpen_momentRegionOne hp

private def momentCurveTwoX (t : ℝ) := 1 + t + t ^ 2
private def momentCurveTwoY (t : ℝ) := ∑ j ∈ Finset.range 6, t ^ j
private def momentCurveTwo (t : ℝ) : ℝ × ℝ := (momentCurveTwoX t, momentCurveTwoY t)
private def momentCurveTwoParam (x : ℝ) := (Real.sqrt (4 * x - 3) - 1) / 2
private def momentCurveTwoGraph (x : ℝ) := momentCurveTwoY (momentCurveTwoParam x)

private lemma momentCurveTwoY_eq (t : ℝ) :
    momentCurveTwoY t = momentCurveTwoX t * (1 + t ^ 3) := by
  norm_num [momentCurveTwoY, momentCurveTwoX, Finset.sum_range_succ]
  ring

private lemma momentCurveTwoParam_spec {x : ℝ} (hx : x ∈ Set.Icc 1 3) :
    momentCurveTwoParam x ∈ Set.Icc 0 1 ∧ momentCurveTwoX (momentCurveTwoParam x) = x := by
  let r := Real.sqrt (4 * x - 3)
  have hd : 0 ≤ 4 * x - 3 := by linarith [hx.1]
  have hr2 : r ^ 2 = 4 * x - 3 := Real.sq_sqrt hd
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : 1 ≤ r :=
    (sq_le_sq₀ (by norm_num) hr0).mp (by nlinarith [hx.1])
  have hr3 : r ≤ 3 := by nlinarith [hx.2]
  constructor
  · constructor <;> dsimp [momentCurveTwoParam, r] <;> linarith
  · dsimp [momentCurveTwoParam, momentCurveTwoX, r]
    nlinarith

private lemma momentCurveTwo_orientation {s u t : ℝ} (hs : 0 ≤ s) (hsu : s < u) (hut : u < t) :
    0 < (momentCurveTwoX u - momentCurveTwoX s) *
          (momentCurveTwoY t - momentCurveTwoY s) -
        (momentCurveTwoY u - momentCurveTwoY s) *
          (momentCurveTwoX t - momentCurveTwoX s) := by
  let P := s ^ 3 * u + s ^ 3 * t + s ^ 3 + s ^ 2 * u ^ 2 +
    2 * s ^ 2 * u * t + 2 * s ^ 2 * u + s ^ 2 * t ^ 2 + 2 * s ^ 2 * t + s ^ 2 +
    s * u ^ 3 + 2 * s * u ^ 2 * t + 2 * s * u ^ 2 + 2 * s * u * t ^ 2 +
    3 * s * u * t + 2 * s * u + s * t ^ 3 + 2 * s * t ^ 2 + 2 * s * t + s +
    u ^ 3 * t + u ^ 3 + u ^ 2 * t ^ 2 + 2 * u ^ 2 * t + u ^ 2 +
    u * t ^ 3 + 2 * u * t ^ 2 + 2 * u * t + u + t ^ 3 + t ^ 2 + t
  have hu : 0 < u := hs.trans_lt hsu
  have ht : 0 < t := hu.trans hut
  have hPrest : 0 ≤ P - t := by
    dsimp [P]
    ring_nf
    positivity
  have hP : 0 < P := by linarith
  have heq :
      (momentCurveTwoX u - momentCurveTwoX s) *
          (momentCurveTwoY t - momentCurveTwoY s) -
        (momentCurveTwoY u - momentCurveTwoY s) *
          (momentCurveTwoX t - momentCurveTwoX s) =
        (u - s) * (t - s) * (t - u) * P := by
    norm_num [momentCurveTwoX, momentCurveTwoY, Finset.sum_range_succ]
    ring
  rw [heq]
  exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hsu) (sub_pos.mpr (hsu.trans hut)))
    (sub_pos.mpr hut)) hP

private theorem momentCurveTwoGraph_strictConvex :
    StrictConvexOn ℝ (Set.Icc 1 3) momentCurveTwoGraph := by
  apply LinearOrder.strictConvexOn_of_lt (convex_Icc 1 3)
  intro x hx y hy hxy a b ha hb hab
  let s := momentCurveTwoParam x
  let t := momentCurveTwoParam y
  let z := a * x + b * y
  let u := momentCurveTwoParam z
  have hs := momentCurveTwoParam_spec hx
  have ht := momentCurveTwoParam_spec hy
  have hzmem : z ∈ Set.Icc (1 : ℝ) 3 := ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have hu := momentCurveTwoParam_spec hzmem
  have hmono {r q : ℝ} (hr : r ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
      (hX : momentCurveTwoX r < momentCurveTwoX q) : r < q := by
    by_contra! h
    have := sub_nonneg.mpr h
    dsimp [momentCurveTwoX] at hX
    nlinarith [mul_nonneg this (by linarith [hr.1, hq.1] : 0 ≤ 1 + r + q)]
  have hxz : x < z := by
    have he : z - x = b * (y - x) := by
      dsimp [z]
      linear_combination hab * x
    nlinarith [he, mul_pos hb (sub_pos.mpr hxy)]
  have hzy : z < y := by
    have he : y - z = a * (y - x) := by
      dsimp [z]
      linear_combination -hab * y
    nlinarith [he, mul_pos ha (sub_pos.mpr hxy)]
  have hsu : s < u := hmono hs.1 hu.1 (by rw [hs.2, hu.2]; exact hxz)
  have hut : u < t := hmono hu.1 ht.1 (by rw [hu.2, ht.2]; exact hzy)
  have ho := momentCurveTwo_orientation hs.1.1 hsu hut
  change momentCurveTwoY u < a * momentCurveTwoY s + b * momentCurveTwoY t
  have hzu : momentCurveTwoX u = a * momentCurveTwoX s + b * momentCurveTwoX t := by
    rw [hu.2, hs.2, ht.2]
  have hxs : 0 < momentCurveTwoX t - momentCurveTwoX s := by
    rw [hs.2, ht.2]
    exact sub_pos.mpr hxy
  have heq : momentCurveTwoX u - momentCurveTwoX s =
      b * (momentCurveTwoX t - momentCurveTwoX s) := by
    rw [hzu]
    linear_combination hab * momentCurveTwoX s
  rw [heq] at ho
  change 0 < b * (momentCurveTwoX t - momentCurveTwoX s) *
      (momentCurveTwoY t - momentCurveTwoY s) -
      (momentCurveTwoY u - momentCurveTwoY s) *
        (momentCurveTwoX t - momentCurveTwoX s) at ho
  have halg : b * (momentCurveTwoX t - momentCurveTwoX s) *
      (momentCurveTwoY t - momentCurveTwoY s) -
      (momentCurveTwoY u - momentCurveTwoY s) *
        (momentCurveTwoX t - momentCurveTwoX s) =
      (momentCurveTwoX t - momentCurveTwoX s) *
        (a * momentCurveTwoY s + b * momentCurveTwoY t - momentCurveTwoY u) := by
    linear_combination -hab *
      (momentCurveTwoX t - momentCurveTwoX s) * momentCurveTwoY s
  rw [halg] at ho
  rcases (mul_pos_iff.mp ho) with h | h
  · linarith [h.2]
  · exfalso
    linarith [hxs, h.1]

private lemma momentCurveTwoParam_X {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    momentCurveTwoParam (momentCurveTwoX t) = t := by
  have hpos : 0 ≤ 2 * t + 1 := by linarith [ht.1]
  dsimp [momentCurveTwoParam, momentCurveTwoX]
  rw [show 4 * (1 + t + t ^ 2) - 3 = (2 * t + 1) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, abs_of_nonneg hpos]
  ring

private lemma momentCurveTwo_graph {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    momentCurveTwoGraph (momentCurveTwoX t) = momentCurveTwoY t := by
  simp only [momentCurveTwoGraph, momentCurveTwoParam_X ht]

private def momentRegionTwo : Set (ℝ × ℝ) :=
  {p | 1 < p.1 ∧ p.1 < 3 ∧ momentCurveTwoGraph p.1 < p.2 ∧
    2 * p.2 < 5 * p.1 - 3}

private lemma continuous_momentCurveTwoGraph : Continuous momentCurveTwoGraph := by
  unfold momentCurveTwoGraph momentCurveTwoParam momentCurveTwoY
  fun_prop

private lemma isOpen_momentRegionTwo : IsOpen momentRegionTwo := by
  change IsOpen {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < 3 ∧
    momentCurveTwoGraph p.1 < p.2 ∧ 2 * p.2 < 5 * p.1 - 3}
  simpa only [Set.ofPred_and, Set.inter_assoc, Function.comp_apply, Pi.mul_apply,
    Pi.sub_apply] using
    (((isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => (1 : ℝ)) continuous_fst).inter
      (isOpen_lt continuous_fst (continuous_const : Continuous fun _ : ℝ × ℝ => (3 : ℝ)))).inter
      (isOpen_lt (continuous_momentCurveTwoGraph.comp continuous_fst) continuous_snd)).inter
      (isOpen_lt ((continuous_const : Continuous fun _ : ℝ × ℝ => (2 : ℝ)).mul continuous_snd)
        (((continuous_const : Continuous fun _ : ℝ × ℝ => (5 : ℝ)).mul continuous_fst).sub
          (continuous_const : Continuous fun _ : ℝ × ℝ => (3 : ℝ))))

private theorem momentCurveTwo_convexHull_subset {p : ℝ × ℝ}
    (hp : p ∈ convexHull ℝ (momentCurveTwo '' Set.Icc 0 1)) :
    1 ≤ p.1 ∧ p.1 ≤ 3 ∧ momentCurveTwoGraph p.1 ≤ p.2 ∧
      2 * p.2 ≤ 5 * p.1 - 3 := by
  let W : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ∧ p.1 ≤ 3 ∧
    momentCurveTwoGraph p.1 ≤ p.2 ∧ 2 * p.2 ≤ 5 * p.1 - 3}
  have hW : Convex ℝ W := by
    intro p hp q hq a b ha hb hab
    have hcv := momentCurveTwoGraph_strictConvex.convexOn.2
      ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩ ha hb hab
    simp only [smul_eq_mul] at hcv
    constructor
    · change 1 ≤ a * p.1 + b * q.1
      nlinarith [mul_le_mul_of_nonneg_left hp.1 ha,
        mul_le_mul_of_nonneg_left hq.1 hb]
    constructor
    · change a * p.1 + b * q.1 ≤ 3
      nlinarith [mul_le_mul_of_nonneg_left hp.2.1 ha,
        mul_le_mul_of_nonneg_left hq.2.1 hb]
    constructor
    · change momentCurveTwoGraph (a * p.1 + b * q.1) ≤ a * p.2 + b * q.2
      nlinarith [mul_le_mul_of_nonneg_left hp.2.2.1 ha,
        mul_le_mul_of_nonneg_left hq.2.2.1 hb]
    · change 2 * (a * p.2 + b * q.2) ≤ 5 * (a * p.1 + b * q.1) - 3
      nlinarith [mul_le_mul_of_nonneg_left hp.2.2.2 ha,
        mul_le_mul_of_nonneg_left hq.2.2.2 hb]
  apply convexHull_min _ hW hp
  rintro p ⟨t, ht, rfl⟩
  have hX0 : 1 ≤ momentCurveTwoX t := by dsimp [momentCurveTwoX]; nlinarith [ht.1, sq_nonneg t]
  have hX1 : momentCurveTwoX t ≤ 3 := by
    dsimp [momentCurveTwoX]
    nlinarith [ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  refine ⟨hX0, hX1, (momentCurveTwo_graph ht).le, ?_⟩
  norm_num [momentCurveTwo, momentCurveTwoX, momentCurveTwoY, Finset.sum_range_succ]
  have hpoly : 0 ≤ 2 * t ^ 3 + 4 * t ^ 2 + 6 * t + 3 := by
    nlinarith [pow_nonneg ht.1 3, sq_nonneg t]
  have hfac : 0 ≤ t * (1 - t) * (2 * t ^ 3 + 4 * t ^ 2 + 6 * t + 3) :=
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) hpoly
  nlinarith [hfac]

private theorem momentRegionTwo_subset_convexHull :
    momentRegionTwo ⊆ convexHull ℝ (momentCurveTwo '' Set.Icc 0 1) := by
  intro p hp
  rcases hp with ⟨hx0, hx1, hlow, hupp⟩
  let f := momentCurveTwoGraph p.1
  let L := (5 * p.1 - 3) / 2
  have hfL : f < L := by dsimp [f, L]; linarith
  have hfy : f < p.2 := hlow
  have hyL : p.2 < L := by dsimp [L]; linarith
  have ht := momentCurveTwoParam_spec (show p.1 ∈ Set.Icc (1 : ℝ) 3 from ⟨hx0.le, hx1.le⟩)
  have hG : (p.1, f) ∈ convexHull ℝ (momentCurveTwo '' Set.Icc 0 1) := by
    apply subset_convexHull ℝ _
    refine ⟨momentCurveTwoParam p.1, ht.1, ?_⟩
    apply Prod.ext
    · simpa [momentCurveTwo] using ht.2
    · rfl
  have h0 : momentCurveTwo 0 ∈ convexHull ℝ (momentCurveTwo '' Set.Icc 0 1) :=
    subset_convexHull ℝ _ ⟨0, by norm_num, rfl⟩
  have h1 : momentCurveTwo 1 ∈ convexHull ℝ (momentCurveTwo '' Set.Icc 0 1) :=
    subset_convexHull ℝ _ ⟨1, by norm_num, rfl⟩
  let r := (3 - p.1) / 2
  let s := (p.1 - 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hs : 0 < s := by dsimp [s]; linarith
  have hrs : r + s = 1 := by dsimp [r, s]; ring
  have hC' := convex_convexHull ℝ _ h0 h1 hr.le hs.le hrs
  have hC : (p.1, L) ∈ convexHull ℝ (momentCurveTwo '' Set.Icc 0 1) := by
    convert hC' using 1
    apply Prod.ext <;>
      norm_num [momentCurveTwo, momentCurveTwoX, momentCurveTwoY,
        Finset.sum_range_succ, smul_eq_mul, r, s, L] <;> ring
  let a := (L - p.2) / (L - f)
  let b := (p.2 - f) / (L - f)
  have hd : 0 < L - f := sub_pos.mpr hfL
  have ha : 0 < a := div_pos (sub_pos.mpr hyL) hd
  have hb : 0 < b := div_pos (sub_pos.mpr hfy) hd
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [hd.ne']
    ring
  have hcombo := convex_convexHull ℝ _ hG hC ha.le hb.le hab
  convert hcombo using 1
  apply Prod.ext
  · change p.1 = a * p.1 + b * p.1
    rw [← add_mul, hab, one_mul]
  · change p.2 = a * f + b * L
    dsimp [a, b]
    field_simp [hd.ne']
    ring

private theorem momentCurveTwo_open_interior_nonempty :
    (interior (convexHull ℝ (momentCurveTwo '' Set.Ioo 0 1))).Nonempty := by
  let pts : Fin 3 → ℝ × ℝ :=
    ![momentCurveTwo (1 / 4), momentCurveTwo (1 / 2), momentCurveTwo (3 / 4)]
  have hne : pts 0 ≠ pts 1 := by
    intro h
    have := congrArg Prod.fst h
    norm_num [pts, momentCurveTwo, momentCurveTwoX] at this
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_not_collinear]
    intro hc
    have hline := hc.mem_affineSpan_of_mem_of_ne
      (Set.mem_range_self (0 : Fin 3)) (Set.mem_range_self (1 : Fin 3))
      (Set.mem_range_self (2 : Fin 3)) hne
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hline
    obtain ⟨r, hr⟩ := hline
    have hr1 := congrArg Prod.fst hr
    have hr2 := congrArg Prod.snd hr
    norm_num [pts, momentCurveTwo, momentCurveTwoX, momentCurveTwoY,
      Finset.sum_range_succ, AffineMap.lineMap_apply] at hr1 hr2
    nlinarith
  have hspanpts : affineSpan ℝ (Set.range pts) = ⊤ :=
    (hind.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by norm_num)
  have hsub : Set.range pts ⊆ momentCurveTwo '' Set.Ioo (0 : ℝ) 1 := by
    intro p hp
    obtain ⟨i, rfl⟩ := hp
    fin_cases i
    · exact ⟨1 / 4, by norm_num, rfl⟩
    · exact ⟨1 / 2, by norm_num, rfl⟩
    · exact ⟨3 / 4, by norm_num, rfl⟩
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  apply top_unique
  rw [← hspanpts]
  exact affineSpan_mono ℝ hsub

private theorem interior_convexHull_momentCurveTwo_subset :
    interior (convexHull ℝ (momentCurveTwo '' Set.Icc 0 1)) ⊆ momentRegionTwo := by
  intro p hp
  have hweak := momentCurveTwo_convexHull_subset (interior_subset hp)
  have hnhds : convexHull ℝ (momentCurveTwo '' Set.Icc 0 1) ∈ 𝓝 p :=
    mem_interior_iff_mem_nhds.mp hp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hpert (dx dy : ℝ) (hd : max |dx| |dy| < ε) :
      (p.1 + dx, p.2 + dy) ∈ convexHull ℝ (momentCurveTwo '' Set.Icc 0 1) := by
    apply hball
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hd
  have hhalfLeft : max |ε / 2| |(0 : ℝ)| < ε := by
    rw [abs_of_pos (half_pos hε), abs_zero, max_eq_left (half_pos hε).le]
    linarith
  have hhalfRight : max |(0 : ℝ)| |ε / 2| < ε := by
    rw [abs_zero, abs_of_pos (half_pos hε), max_eq_right (half_pos hε).le]
    linarith
  have hx0 : 1 < p.1 := by
    rcases hweak.1.eq_or_lt with h | h
    · have bad := (momentCurveTwo_convexHull_subset
        (hpert (-ε / 2) 0 (by
          have he : -ε / 2 = -(ε / 2) := by ring
          rw [he, abs_neg]
          exact hhalfLeft))).1
      linarith
    · exact h
  have hx1 : p.1 < 3 := by
    rcases hweak.2.1.eq_or_lt with h | h
    · have bad := (momentCurveTwo_convexHull_subset
        (hpert (ε / 2) 0 hhalfLeft)).2.1
      linarith
    · exact h
  have hlow : momentCurveTwoGraph p.1 < p.2 := by
    rcases hweak.2.2.1.eq_or_lt with h | h
    · have bad := (momentCurveTwo_convexHull_subset
        (hpert 0 (-ε / 2) (by
          have he : -ε / 2 = -(ε / 2) := by ring
          rw [he, abs_neg]
          exact hhalfRight))).2.2.1
      norm_num at bad
      linarith
    · exact h
  have hupp : 2 * p.2 < 5 * p.1 - 3 := by
    rcases hweak.2.2.2.eq_or_lt with h | h
    · have bad := (momentCurveTwo_convexHull_subset
        (hpert 0 (ε / 2) hhalfRight)).2.2.2
      linarith
    · exact h
  exact ⟨hx0, hx1, hlow, hupp⟩

private theorem momentCurveTwo_interior :
    interior (convexHull ℝ (momentCurveTwo '' Set.Ioo 0 1)) = momentRegionTwo := by
  let C := convexHull ℝ (momentCurveTwo '' Set.Ioo (0 : ℝ) 1)
  let K := convexHull ℝ (momentCurveTwo '' Set.Icc (0 : ℝ) 1)
  have hCK : C ⊆ K := convexHull_mono (Set.image_mono Set.Ioo_subset_Icc_self)
  have hKC : K ⊆ closure C := by
    apply convexHull_min
    · have himage : momentCurveTwo '' Set.Icc (0 : ℝ) 1 ⊆
          closure (momentCurveTwo '' Set.Ioo 0 1) := by
        rw [← closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)]
        apply image_closure_subset_closure_image
        unfold momentCurveTwo momentCurveTwoX momentCurveTwoY
        fun_prop
      exact himage.trans (closure_mono (subset_convexHull ℝ _))
    · exact (convex_convexHull ℝ _).closure
  have hIntClosure : interior (closure C) = interior C :=
    (convex_convexHull ℝ _).interior_closure_eq_interior_of_nonempty_interior
      momentCurveTwo_open_interior_nonempty
  apply Set.Subset.antisymm
  · exact (interior_mono hCK).trans interior_convexHull_momentCurveTwo_subset
  · intro p hp
    rw [← hIntClosure]
    exact interior_maximal
      (fun q hq => hKC (momentRegionTwo_subset_convexHull hq)) isOpen_momentRegionTwo hp

private def sumLinear : V3 →ₗ[ℝ] ℝ where
  toFun v := ∑ i, v i
  map_add' := by intro v w; simp [sum_add_distrib]
  map_smul' := by
    intro r v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]

private lemma massPlane_direction : massPlane.direction = LinearMap.ker sumLinear := by
  let p0 : V3 := ![1, 0, 0]
  have hp0 : p0 ∈ massPlane := by
    change ∑ i, p0 i = 1
    norm_num [p0, Fin.sum_univ_succ]
  ext v
  constructor
  · intro hv
    rw [AffineSubspace.mem_direction_iff_eq_vsub_right hp0] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    change ∑ i, (p - p0) i = 0
    simp only [Pi.sub_apply, sum_sub_distrib]
    change ∑ i, p i = 1 at hp
    rw [hp]
    norm_num [p0, Fin.sum_univ_succ]
  · intro hv
    rw [AffineSubspace.mem_direction_iff_eq_vsub_right hp0]
    let p := v + p0
    refine ⟨p, ?_, ?_⟩
    · change ∑ i, p i = 1
      dsimp [p]
      rw [sum_add_distrib]
      change ∑ i, v i = 0 at hv
      rw [hv]
      norm_num [p0, Fin.sum_univ_succ]
    · dsimp [p]
      simp

private lemma finrank_massPlane_direction : Module.finrank ℝ massPlane.direction = 2 := by
  rw [massPlane_direction]
  have hrange : LinearMap.range sumLinear = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    refine ⟨(![r, 0, 0] : V3), ?_⟩
    norm_num [sumLinear, Fin.sum_univ_succ]
  have h := LinearMap.finrank_range_add_finrank_ker sumLinear
  rw [hrange] at h
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ ℝ) = 1 := by norm_num
  have hV : Module.finrank ℝ V3 = 3 := by
    norm_num [Module.finrank_fintype_fun_eq_card]
  rw [htop, hV] at h
  apply Nat.add_left_cancel (n := 1)
  simpa using h

private def normalizedCurveOne (t : ℝ) : V3 := normalize ![6, 2 * t ^ 2, t ^ 5]
private def normalizedCurveTwo (t : ℝ) : V3 :=
  normalize ![6, 2 * (∑ j ∈ Finset.range 3, t ^ j), ∑ j ∈ Finset.range 6, t ^ j]

private lemma chart_normalize {v : V3} (hv0 : v 0 ≠ 0) (hs : ∑ i, v i ≠ 0) :
    chart (normalize v) = chart v := by
  apply Prod.ext <;> dsimp [chart, normalize] <;> field_simp [hv0, hs]

private lemma rawCurveOne_pos {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (i : Fin 3) :
    0 < (![6, 2 * t ^ 2, t ^ 5] : V3) i := by
  fin_cases i
  · norm_num
  · change 0 < 2 * t ^ 2
    exact mul_pos (by norm_num) (sq_pos_of_pos ht.1)
  · change 0 < t ^ 5
    exact pow_pos ht.1 5

private lemma rawCurveTwo_pos {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (i : Fin 3) :
    0 < (![6, 2 * (∑ j ∈ Finset.range 3, t ^ j),
      ∑ j ∈ Finset.range 6, t ^ j] : V3) i := by
  have ht0 := ht.1
  fin_cases i
  · norm_num
  · norm_num [Finset.sum_range_succ]
    positivity
  · norm_num [Finset.sum_range_succ]
    positivity

private lemma normalizedCurveOne_pos {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (i : Fin 3) :
    0 < normalizedCurveOne t i := by
  exact (normalize_pos_sum (by decide) (rawCurveOne_pos ht)).1 i

private lemma normalizedCurveTwo_pos {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (i : Fin 3) :
    0 < normalizedCurveTwo t i := by
  exact (normalize_pos_sum (by decide) (rawCurveTwo_pos ht)).1 i

private lemma normalizedCurveOne_mass {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    normalizedCurveOne t ∈ massPlane := by
  exact (normalize_pos_sum (by decide) (rawCurveOne_pos ht)).2

private lemma normalizedCurveTwo_mass {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    normalizedCurveTwo t ∈ massPlane := by
  exact (normalize_pos_sum (by decide) (rawCurveTwo_pos ht)).2

private lemma chart_normalizedCurveOne {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    chart (normalizedCurveOne t) = momentCurveOne t := by
  rw [normalizedCurveOne, chart_normalize (by norm_num) (by
    exact (sum_pos (fun i _ => rawCurveOne_pos ht i) univ_nonempty).ne')]
  norm_num [chart, momentCurveOne]
  ring

private lemma chart_normalizedCurveTwo {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    chart (normalizedCurveTwo t) = momentCurveTwo t := by
  rw [normalizedCurveTwo, chart_normalize (by norm_num) (by
    exact (sum_pos (fun i _ => rawCurveTwo_pos ht i) univ_nonempty).ne')]
  norm_num [chart, momentCurveTwo, momentCurveTwoX, momentCurveTwoY,
    Finset.sum_range_succ]
  ring

private theorem affineSpan_normalizedCurveOne :
    affineSpan ℝ (normalizedCurveOne '' Set.Ioo 0 1) = massPlane := by
  let pts : Fin 3 → V3 :=
    ![normalizedCurveOne (1 / 4), normalizedCurveOne (1 / 2), normalizedCurveOne (3 / 4)]
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_not_collinear]
    intro hc
    have hne : pts 0 ≠ pts 1 := by
      intro h
      have := congrFun h 1
      norm_num [pts, normalizedCurveOne, normalize, Fin.sum_univ_succ] at this
    have hline := hc.mem_affineSpan_of_mem_of_ne
      (Set.mem_range_self (0 : Fin 3)) (Set.mem_range_self (1 : Fin 3))
      (Set.mem_range_self (2 : Fin 3)) hne
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hline
    obtain ⟨r, hr⟩ := hline
    have hr1 := congrFun hr 1
    have hr2 := congrFun hr 2
    norm_num [pts, normalizedCurveOne, normalize, Fin.sum_univ_succ,
      AffineMap.lineMap_apply] at hr1 hr2
    nlinarith
  have hpts : Set.range pts ⊆ massPlane := by
    intro p hp
    obtain ⟨i, rfl⟩ := hp
    fin_cases i <;> apply normalizedCurveOne_mass <;> norm_num
  have hspanpts : affineSpan ℝ (Set.range pts) = massPlane :=
    hind.affineSpan_eq_of_le_of_card_eq_finrank_add_one
      ((affineSpan_le).2 hpts) (by rw [finrank_massPlane_direction]; norm_num)
  apply le_antisymm
  · apply affineSpan_le.2
    rintro _ ⟨t, ht, rfl⟩
    exact normalizedCurveOne_mass ht
  · rw [← hspanpts]
    apply affineSpan_mono ℝ
    intro p hp
    obtain ⟨i, rfl⟩ := hp
    fin_cases i
    · exact ⟨1 / 4, by norm_num, rfl⟩
    · exact ⟨1 / 2, by norm_num, rfl⟩
    · exact ⟨3 / 4, by norm_num, rfl⟩

private theorem affineSpan_normalizedCurveTwo :
    affineSpan ℝ (normalizedCurveTwo '' Set.Ioo 0 1) = massPlane := by
  let pts : Fin 3 → V3 :=
    ![normalizedCurveTwo (1 / 4), normalizedCurveTwo (1 / 2), normalizedCurveTwo (3 / 4)]
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_not_collinear]
    intro hc
    have hne : pts 0 ≠ pts 1 := by
      intro h
      have hchart := congrArg chart h
      rw [show chart (pts 0) = momentCurveTwo (1 / 4) by
          exact chart_normalizedCurveTwo (by norm_num),
        show chart (pts 1) = momentCurveTwo (1 / 2) by
          exact chart_normalizedCurveTwo (by norm_num)] at hchart
      have := congrArg Prod.fst hchart
      norm_num [momentCurveTwo, momentCurveTwoX] at this
    have hline := hc.mem_affineSpan_of_mem_of_ne
      (Set.mem_range_self (0 : Fin 3)) (Set.mem_range_self (1 : Fin 3))
      (Set.mem_range_self (2 : Fin 3)) hne
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hline
    obtain ⟨r, hr⟩ := hline
    have hr1 := congrFun hr 1
    have hr2 := congrFun hr 2
    norm_num [pts, normalizedCurveTwo, normalize, Fin.sum_univ_succ,
      Finset.sum_range_succ, AffineMap.lineMap_apply] at hr1 hr2
    nlinarith
  have hpts : Set.range pts ⊆ massPlane := by
    intro p hp
    obtain ⟨i, rfl⟩ := hp
    fin_cases i <;> apply normalizedCurveTwo_mass <;> norm_num
  have hspanpts : affineSpan ℝ (Set.range pts) = massPlane :=
    hind.affineSpan_eq_of_le_of_card_eq_finrank_add_one
      ((affineSpan_le).2 hpts) (by rw [finrank_massPlane_direction]; norm_num)
  apply le_antisymm
  · apply affineSpan_le.2
    rintro _ ⟨t, ht, rfl⟩
    exact normalizedCurveTwo_mass ht
  · rw [← hspanpts]
    apply affineSpan_mono ℝ
    intro p hp
    obtain ⟨i, rfl⟩ := hp
    fin_cases i
    · exact ⟨1 / 4, by norm_num, rfl⟩
    · exact ⟨1 / 2, by norm_num, rfl⟩
    · exact ⟨3 / 4, by norm_num, rfl⟩

private theorem momentRegionOne_fan {p : ℝ × ℝ} (hp : p ∈ momentRegionOne) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧
      p = a • (1, 1) + b • momentCurveOne t := by
  rcases hp with ⟨hx0, hx1, hy0, hyx, hpow⟩
  let s := Real.sqrt p.1
  have hs0 : 0 < s := Real.sqrt_pos.2 hx0
  have hs2 : s ^ 2 = p.1 := Real.sq_sqrt hx0.le
  have hs1 : s < 1 := (Real.sqrt_lt' (by norm_num)).2 (by simpa using hx1)
  have hs5_nonneg : 0 ≤ s ^ 5 := pow_nonneg hs0.le 5
  have hs5_sq : (s ^ 5) ^ 2 = p.1 ^ 5 := by
    calc
      (s ^ 5) ^ 2 = (s ^ 2) ^ 5 := by ring
      _ = p.1 ^ 5 := by rw [hs2]
  have hs5y : s ^ 5 < p.2 := (sq_lt_sq₀ hs5_nonneg hy0.le).mp (by simpa [hs5_sq] using hpow)
  let h (t : ℝ) := (1 - t ^ 5) / (1 - t ^ 2)
  let R := (1 - p.2) / (1 - p.1)
  have hden (t : ℝ) (ht : t ∈ Set.Icc 0 s) : 1 - t ^ 2 ≠ 0 := by
    exact (sub_pos.mpr (pow_lt_one₀ ht.1 (ht.2.trans_lt hs1) (by norm_num))).ne'
  have hcont : ContinuousOn h (Set.Icc 0 s) := by
    exact (continuous_const.sub (continuous_id.pow 5)).continuousOn.div
      (continuous_const.sub (continuous_id.pow 2)).continuousOn hden
  have h0R : h 0 < R := by
    dsimp [h, R]
    rw [lt_div_iff₀ (sub_pos.mpr hx1)]
    norm_num
    linarith
  have hRs : R < h s := by
    dsimp [h, R]
    rw [hs2]
    exact (div_lt_div_iff_of_pos_right (sub_pos.mpr hx1)).2 (by linarith)
  obtain ⟨t, ht, hRt⟩ := intermediate_value_Icc hs0.le hcont ⟨h0R.le, hRs.le⟩
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact (h0R.ne hRt).elim
    · exact ht0
  have hts : t < s := by
    rcases ht.2.eq_or_lt with rfl | hts
    · exact (hRs.ne hRt.symm).elim
    · exact hts
  have ht1 : t < 1 := hts.trans hs1
  have ht2x : t ^ 2 < p.1 := by rw [← hs2]; exact pow_lt_pow_left₀ hts ht0.le (by norm_num)
  let a := (p.1 - t ^ 2) / (1 - t ^ 2)
  let b := 1 - a
  have hden' : 0 < 1 - t ^ 2 := sub_pos.mpr (pow_lt_one₀ ht0.le ht1 (by norm_num))
  have ha : 0 < a := div_pos (sub_pos.mpr ht2x) hden'
  have ha1 : a < 1 := (div_lt_one hden').2 (by linarith)
  have hb : 0 < b := sub_pos.mpr ha1
  have hab : a + b = 1 := by simp [b]
  have hx : a * 1 + b * t ^ 2 = p.1 := by
    dsimp [a, b]
    field_simp [hden'.ne']
    ring
  have hy : a * 1 + b * t ^ 5 = p.2 := by
    have hratio : (1 - t ^ 5) / (1 - t ^ 2) = (1 - p.2) / (1 - p.1) := hRt
    dsimp [a, b]
    field_simp [hden'.ne', (sub_pos.mpr hx1).ne'] at hratio ⊢
    nlinarith
  refine ⟨t, ⟨ht0, ht1⟩, a, b, ha, hb, hab, ?_⟩
  apply Prod.ext
  · change p.1 = a * 1 + b * t ^ 2
    exact hx.symm
  · change p.2 = a * 1 + b * t ^ 5
    exact hy.symm

private theorem momentRegionTwo_fan {p : ℝ × ℝ} (hp : p ∈ momentRegionTwo) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧
      p = a • (1, 1) + b • momentCurveTwo t := by
  rcases hp with ⟨hx0, hx1, hlow, hupp⟩
  let s := momentCurveTwoParam p.1
  have hs := momentCurveTwoParam_spec (show p.1 ∈ Set.Icc (1 : ℝ) 3 from ⟨hx0.le, hx1.le⟩)
  have hs0 : 0 < s := by
    rcases hs.1.1.eq_or_lt with h | h
    · rw [← hs.2] at hx0
      dsimp [momentCurveTwoX] at hx0
      nlinarith
    · exact h
  have hs1 : s < 1 := by
    rcases hs.1.2.eq_or_lt with h | h
    · rw [← hs.2] at hx1
      dsimp [momentCurveTwoX] at hx1
      nlinarith
    · exact h
  let g (t : ℝ) := (momentCurveTwoY t - 1) / (momentCurveTwoX t - 1)
  let R := (p.2 - 1) / (p.1 - 1)
  have hden (t : ℝ) (ht : t ∈ Set.Icc s 1) : momentCurveTwoX t - 1 ≠ 0 := by
    have ht0 : 0 < t := hs0.trans_le ht.1
    dsimp [momentCurveTwoX]
    nlinarith [sq_nonneg t]
  have hcont : ContinuousOn g (Set.Icc s 1) := by
    have hX : Continuous momentCurveTwoX := by
      unfold momentCurveTwoX
      fun_prop
    have hY : Continuous momentCurveTwoY := by
      unfold momentCurveTwoY
      fun_prop
    exact (hY.sub continuous_const).continuousOn.div
      (hX.sub continuous_const).continuousOn hden
  have hgsR : g s < R := by
    have hYs : momentCurveTwoY s = momentCurveTwoGraph p.1 := by
      rw [← momentCurveTwo_graph hs.1, hs.2]
    dsimp [g, R]
    rw [hs.2, hYs]
    exact (div_lt_div_iff_of_pos_right (sub_pos.mpr hx0)).2 (by linarith)
  have hRg1 : R < g 1 := by
    dsimp [g, R, momentCurveTwoX, momentCurveTwoY]
    norm_num [Finset.sum_range_succ]
    rw [div_lt_iff₀ (sub_pos.mpr hx0)]
    linarith
  obtain ⟨t, ht, hRt⟩ := intermediate_value_Icc hs1.le hcont ⟨hgsR.le, hRg1.le⟩
  have hst : s < t := by
    rcases ht.1.eq_or_lt with rfl | h
    · exact (hgsR.ne hRt).elim
    · exact h
  have ht1 : t < 1 := by
    rcases ht.2.eq_or_lt with rfl | h
    · exact (hRg1.ne hRt.symm).elim
    · exact h
  have ht0 : 0 < t := hs0.trans hst
  have hXt : p.1 < momentCurveTwoX t := by
    rw [← hs.2]
    dsimp [momentCurveTwoX]
    nlinarith [mul_pos (sub_pos.mpr hst) (by linarith [hs0] : 0 < 1 + s + t)]
  let a := (momentCurveTwoX t - p.1) / (momentCurveTwoX t - 1)
  let b := (p.1 - 1) / (momentCurveTwoX t - 1)
  have hden' : 0 < momentCurveTwoX t - 1 := by linarith
  have ha : 0 < a := div_pos (sub_pos.mpr hXt) hden'
  have hb : 0 < b := div_pos (sub_pos.mpr hx0) hden'
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [hden'.ne']
    ring
  have hx : a * 1 + b * momentCurveTwoX t = p.1 := by
    dsimp [a, b]
    field_simp [hden'.ne']
    ring
  have hy : a * 1 + b * momentCurveTwoY t = p.2 := by
    have hratio : (momentCurveTwoY t - 1) / (momentCurveTwoX t - 1) =
        (p.2 - 1) / (p.1 - 1) := hRt
    dsimp [a, b]
    field_simp [hden'.ne', (sub_pos.mpr hx0).ne'] at hratio ⊢
    nlinarith
  refine ⟨t, ⟨ht0, ht1⟩, a, b, ha, hb, hab, ?_⟩
  apply Prod.ext
  · change p.1 = a * 1 + b * momentCurveTwoX t
    exact hx.symm
  · change p.2 = a * 1 + b * momentCurveTwoY t
    exact hy.symm

private lemma momentRegionOne_of_fan {t a b : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a • (1, 1) + b • momentCurveOne t ∈ momentRegionOne := by
  norm_num [momentRegionOne, momentCurveOne, smul_eq_mul]
  have ht2 : t ^ 2 < 1 := pow_lt_one₀ ht.1.le ht.2 (by norm_num)
  have ht5 : t ^ 5 < t ^ 2 := by
    have ht3 : t ^ 3 < 1 := pow_lt_one₀ ht.1.le ht.2 (by norm_num)
    nlinarith [mul_pos (sq_pos_of_pos ht.1) (sub_pos.mpr ht3)]
  have hj := (strictConvexOn_rpow (p := (5 / 2 : ℝ)) (by norm_num)).2
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show t ^ 2 ∈ Set.Ici 0 from sq_nonneg t)
    (by nlinarith : (1 : ℝ) ≠ t ^ 2) ha hb hab
  have hrpow : (t ^ 2) ^ (5 / 2 : ℝ) = t ^ 5 := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1.le]
    norm_num [Real.rpow_natCast]
  have hJ : (a + b * t ^ 2) ^ (5 / 2 : ℝ) < a + b * t ^ 5 := by
    norm_num [smul_eq_mul, hrpow] at hj ⊢
    exact hj
  have hx0 : 0 < a + b * t ^ 2 := by
    nlinarith [mul_nonneg hb.le (sq_nonneg t)]
  have hy0 : 0 < a + b * t ^ 5 := by
    nlinarith [mul_nonneg hb.le (pow_nonneg ht.1.le 5)]
  have hsq : ((a + b * t ^ 2) ^ (5 / 2 : ℝ)) ^ 2 = (a + b * t ^ 2) ^ 5 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx0.le]
    norm_num [Real.rpow_natCast]
  refine ⟨hx0, by nlinarith [mul_pos hb (sub_pos.mpr ht2)], hy0,
    by nlinarith [mul_pos hb (sub_pos.mpr ht5)], ?_⟩
  rw [← hsq]
  exact pow_lt_pow_left₀ hJ (Real.rpow_nonneg hx0.le _) (by norm_num)

private lemma momentRegionTwo_of_fan {t a b : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a • (1, 1) + b • momentCurveTwo t ∈ momentRegionTwo := by
  let x := a + b * momentCurveTwoX t
  let y := a + b * momentCurveTwoY t
  have hXt1 : 1 < momentCurveTwoX t := by
    dsimp [momentCurveTwoX]
    nlinarith [ht.1, sq_nonneg t]
  have hXt3 : momentCurveTwoX t < 3 := by
    dsimp [momentCurveTwoX]
    nlinarith [ht.2, mul_pos ht.1 (sub_pos.mpr ht.2)]
  have hstrict := momentCurveTwoGraph_strictConvex.2
    (show (1 : ℝ) ∈ Set.Icc 1 3 by norm_num)
    (show momentCurveTwoX t ∈ Set.Icc 1 3 from ⟨hXt1.le, hXt3.le⟩)
    (by nlinarith : (1 : ℝ) ≠ momentCurveTwoX t) ha hb hab
  have hgraph1 : momentCurveTwoGraph 1 = 1 := by
    norm_num [momentCurveTwoGraph, momentCurveTwoParam, momentCurveTwoY,
      Finset.sum_range_succ]
  have hgraphT : momentCurveTwoGraph (momentCurveTwoX t) = momentCurveTwoY t :=
    momentCurveTwo_graph ⟨ht.1.le, ht.2.le⟩
  rw [hgraph1, hgraphT] at hstrict
  norm_num at hstrict
  have hlow : momentCurveTwoGraph x < y := by
    simpa [x, y] using hstrict
  have hgap : 0 < 5 * momentCurveTwoX t - 3 - 2 * momentCurveTwoY t := by
    norm_num [momentCurveTwoX, momentCurveTwoY, Finset.sum_range_succ]
    have hpoly : 0 < 2 * t ^ 3 + 4 * t ^ 2 + 6 * t + 3 := by
      nlinarith [pow_pos ht.1 3, sq_nonneg t]
    nlinarith [mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) hpoly]
  norm_num [momentRegionTwo, momentCurveTwo, smul_eq_mul]
  change 1 < x ∧ x < 3 ∧ momentCurveTwoGraph x < y ∧ 2 * y < 5 * x - 3
  refine ⟨by dsimp [x]; nlinarith, by dsimp [x]; nlinarith, hlow, ?_⟩
  dsimp [x, y]
  nlinarith [mul_pos hb hgap]

private def twoEpochVector (t u v : ℝ) : V3 :=
  ![u + (v - u) * t, (u + (v - u) * t ^ 3) / 3,
    (u + (v - u) * t ^ 6) / 6]

private lemma twoEpochVector_mem {t u v : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hu : 0 < u) (hv : 0 < v) : twoEpochVector t u v ∈ coalSet 4 2 := by
  let x : ℕ → ℝ := fun j => if j = 0 then t else 0
  let y : ℕ → ℝ := fun j => if j = 0 then u else v
  apply (mem_coalSet_iff_epochSum (by decide) _).2
  refine ⟨x, y, ?_, ?_, ?_, fun i => ?_⟩
  · intro j hj
    have : j = 0 := by omega
    subst j
    simpa [x] using ht
  · simp [x]
  · intro j hj
    by_cases h : j = 0
    · simp [y, h, hu]
    · simp [y, h, hv]
  · fin_cases i <;>
      norm_num [twoEpochVector, epochSum, sum_range_succ, x, y, Nat.choose] <;> ring

private lemma twoEpochVector_pos {t u v : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hu : 0 < u) (hv : 0 < v) (i : Fin 3) : 0 < twoEpochVector t u v i := by
  have hpow (n : ℕ) (hn : 0 < n) : 0 < u + (v - u) * t ^ n := by
    have ht0 : 0 < t ^ n := pow_pos ht.1 n
    have ht1 : t ^ n < 1 := pow_lt_one₀ ht.1.le ht.2 hn.ne'
    nlinarith [mul_pos hu (sub_pos.mpr ht1), mul_pos hv ht0]
  fin_cases i
  · simpa [twoEpochVector] using hpow 1 (by norm_num)
  · simpa [twoEpochVector] using div_pos (hpow 3 (by norm_num)) (by norm_num : (0 : ℝ) < 3)
  · simpa [twoEpochVector] using div_pos (hpow 6 (by norm_num)) (by norm_num : (0 : ℝ) < 6)

private lemma chart_twoEpoch_normalize {t u v : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hu : 0 < u) (hv : 0 < v) :
    chart (normalize (twoEpochVector t u v)) = chart (twoEpochVector t u v) := by
  apply chart_normalize
  · exact (twoEpochVector_pos ht hu hv 0).ne'
  · exact (sum_pos (fun i _ => twoEpochVector_pos ht hu hv i) univ_nonempty).ne'

private lemma fanOne_chart_mem {t a b : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a • (1, 1) + b • momentCurveOne t ∈ chart '' (normalize '' coalSet 4 2) := by
  let u := a
  let v := a + b / t
  have hv : 0 < v := by
    dsimp [v]
    exact add_pos ha (div_pos hb ht.1)
  let c := twoEpochVector t u v
  refine ⟨normalize c, ⟨c, twoEpochVector_mem ht ha hv, rfl⟩, ?_⟩
  rw [chart_twoEpoch_normalize ht ha hv]
  have haeq : a = 1 - b := by linarith
  apply Prod.ext <;> dsimp [chart, c, twoEpochVector, u, v, momentCurveOne] <;>
    rw [haeq] <;> field_simp [ht.1.ne'] <;> ring

private lemma fanTwo_chart_mem {t a b : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a • (1, 1) + b • momentCurveTwo t ∈ chart '' (normalize '' coalSet 4 2) := by
  let v := a
  let u := a + b / (1 - t)
  have hu : 0 < u := by
    dsimp [u]
    exact add_pos ha (div_pos hb (sub_pos.mpr ht.2))
  let c := twoEpochVector t u v
  refine ⟨normalize c, ⟨c, twoEpochVector_mem ht hu ha, rfl⟩, ?_⟩
  rw [chart_twoEpoch_normalize ht hu ha]
  have haeq : a = 1 - b := by linarith
  have hd : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hc0 : c 0 = 1 := by
    dsimp [c, twoEpochVector, u, v]
    rw [haeq]
    field_simp [hd]
    ring
  have hgeom3 : (1 - t ^ 3) * (1 - t)⁻¹ = 1 + t + t ^ 2 := by
    field_simp [hd]
    ring
  have hgeom6 : (1 - t ^ 6) * (1 - t)⁻¹ =
      1 + t + t ^ 2 + t ^ 3 + t ^ 4 + t ^ 5 := by
    field_simp [hd]
    ring
  apply Prod.ext
  · change 3 * c 1 / c 0 = a * 1 + b * momentCurveTwoX t
    rw [hc0]
    norm_num
    dsimp [c, twoEpochVector, u, v, momentCurveTwoX]
    rw [haeq]
    calc
      _ = 1 - b + b * ((1 - t ^ 3) * (1 - t)⁻¹) := by ring
      _ = _ := by rw [hgeom3]
  · change 6 * c 2 / c 0 = a * 1 + b * momentCurveTwoY t
    rw [hc0]
    norm_num
    dsimp [c, twoEpochVector, u, v, momentCurveTwoY]
    norm_num [Finset.sum_range_succ]
    rw [haeq]
    calc
      _ = 1 - b + b * ((1 - t ^ 6) * (1 - t)⁻¹) := by ring
      _ = _ := by rw [hgeom6]

private theorem mem_coalSet_four_two_iff (c : V3) :
    c ∈ coalSet 4 2 ↔ ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ u v : ℝ,
      0 < u ∧ 0 < v ∧ c = twoEpochVector t u v := by
  constructor
  · intro hc
    obtain ⟨x, y, hx, hlast, hy, hcoord⟩ :=
      (mem_coalSet_iff_epochSum (n := 4) (k := 2) (by decide) c).1 hc
    let t := x 0
    let u := y 0
    let v := y 1
    have ht : t ∈ Set.Ioo (0 : ℝ) 1 := hx 0 (by decide)
    have hu : 0 < u := hy 0 (by decide)
    have hv : 0 < v := hy 1 (by decide)
    norm_num at hlast
    refine ⟨t, ht, u, v, hu, hv, funext fun i => ?_⟩
    have he := hcoord i
    fin_cases i <;>
      norm_num [twoEpochVector, epochSum, sum_range_succ, t, u, v, Nat.choose] at he ⊢ <;>
      rw [he, hlast] <;> ring
  · rintro ⟨t, ht, u, v, hu, hv, rfl⟩
    exact twoEpochVector_mem ht hu hv

private lemma chart_normalizedCoal_mem {z : V3} (hz : z ∈ normalize '' coalSet 4 2) :
    chart z = (1, 1) ∨ chart z ∈ momentRegionOne ∨ chart z ∈ momentRegionTwo := by
  obtain ⟨c, hc, rfl⟩ := hz
  obtain ⟨t, ht, u, v, hu, hv, rfl⟩ := (mem_coalSet_four_two_iff c).1 hc
  rw [chart_twoEpoch_normalize ht hu hv]
  by_cases huv : u = v
  · left
    subst v
    apply Prod.ext <;> dsimp [chart, twoEpochVector] <;> field_simp [hu.ne'] <;> ring
  · rcases lt_or_gt_of_ne huv with huv | hvu
    · right; left
      let d := v - u
      let b := d * t / (u + d * t)
      let a := 1 - b
      have hd : 0 < d := sub_pos.mpr huv
      have hden : 0 < u + d * t := add_pos hu (mul_pos hd ht.1)
      have hb : 0 < b := div_pos (mul_pos hd ht.1) hden
      have hb1 : b < 1 := (div_lt_one hden).2 (by linarith)
      have ha : 0 < a := sub_pos.mpr hb1
      have hab : a + b = 1 := by simp [a]
      have hc0 : twoEpochVector t u v 0 = u + d * t := by
        dsimp [twoEpochVector, d]
      have hvrel : v = u + d := by dsimp [d]; ring
      have haform : a = u / (u + d * t) := by
        dsimp [a, b]
        field_simp [hden.ne']
        ring
      have heq : chart (twoEpochVector t u v) =
          a • (1, 1) + b • momentCurveOne t := by
        apply Prod.ext
        · change 3 * ((u + (v - u) * t ^ 3) / 3) / twoEpochVector t u v 0 =
            a * 1 + b * t ^ 2
          rw [hc0]
          rw [haform]
          dsimp [b]
          rw [hvrel]
          field_simp [hden.ne']
          ring
        · change 6 * ((u + (v - u) * t ^ 6) / 6) / twoEpochVector t u v 0 =
            a * 1 + b * t ^ 5
          rw [hc0]
          rw [haform]
          dsimp [b]
          rw [hvrel]
          field_simp [hden.ne']
          ring
      rw [heq]
      exact momentRegionOne_of_fan ht ha hb hab
    · right; right
      let d := u - v
      let b := d * (1 - t) / (u - d * t)
      let a := 1 - b
      have hd : 0 < d := sub_pos.mpr hvu
      have hden : 0 < u - d * t := by
        dsimp [d]
        nlinarith [mul_pos hv (sub_pos.mpr ht.2), mul_pos hu ht.1]
      have hb : 0 < b := div_pos (mul_pos hd (sub_pos.mpr ht.2)) hden
      have hb1 : b < 1 := (div_lt_one hden).2 (by dsimp [d]; nlinarith)
      have ha : 0 < a := sub_pos.mpr hb1
      have hab : a + b = 1 := by simp [a]
      have hc0 : twoEpochVector t u v 0 = u - d * t := by
        dsimp [twoEpochVector, d]
        ring
      have hvrel : v = u - d := by dsimp [d]; ring
      have haform : a = v / (u - d * t) := by
        dsimp [a, b]
        rw [hvrel]
        field_simp [hden.ne']
        ring
      have heq : chart (twoEpochVector t u v) =
          a • (1, 1) + b • momentCurveTwo t := by
        apply Prod.ext
        · change 3 * ((u + (v - u) * t ^ 3) / 3) / twoEpochVector t u v 0 =
            a * 1 + b * momentCurveTwoX t
          rw [hc0]
          rw [haform]
          dsimp [b, momentCurveTwoX]
          rw [hvrel]
          field_simp [hden.ne']
          ring
        · change 6 * ((u + (v - u) * t ^ 6) / 6) / twoEpochVector t u v 0 =
            a * 1 + b * momentCurveTwoY t
          rw [hc0]
          rw [haform]
          dsimp [b, momentCurveTwoY]
          norm_num [Finset.sum_range_succ]
          rw [hvrel]
          field_simp [hden.ne']
          ring
      rw [heq]
      exact momentRegionTwo_of_fan ht ha hb hab

private theorem intrinsicInterior_chart (C : Set V3)
    (hspan : affineSpan ℝ C = massPlane) (hpos : ∀ v ∈ C, 0 < v 0) :
    chart '' intrinsicInterior ℝ C = interior (chart '' C) := by
  let S : Set massPlane := ((↑) : massPlane → V3) ⁻¹' C
  have hSpos : S ⊆ positiveMassPlane := by
    intro v hv
    exact hpos v (by simpa [S] using hv)
  have himage : (fun v : massPlane => chart (v : V3)) '' S = chart '' C := by
    ext q
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      have hvm : v ∈ massPlane := by
        rw [← hspan]
        exact subset_affineSpan ℝ C hv
      exact ⟨⟨v, hvm⟩, hv, rfl⟩
  rw [intrinsicInterior, hspan]
  change chart '' (((↑) : massPlane → V3) '' interior S) = _
  rw [Set.image_image, chart_image_interior S hSpos, himage]

private lemma convexHull_zero_pos {G : Set V3} (hpos : ∀ v ∈ G, 0 < v 0)
    {z : V3} (hz : z ∈ convexHull ℝ G) : 0 < z 0 := by
  let H : Set V3 := {v | 0 < v 0}
  have hH : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change 0 < x 0 at hx
    change 0 < y 0 at hy
    change 0 < (a • x + b • y) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ha0 : a = 0
    · subst a
      have hb1 : b = 1 := by linarith
      simpa [hb1] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hx)
        (mul_nonneg hb hy.le)
  exact convexHull_min (fun v hv => hpos v hv) hH hz

private theorem chart_normalizedCoal :
    chart '' (normalize '' coalSet 4 2) = {(1, 1)} ∪ momentRegionOne ∪ momentRegionTwo := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases chart_normalizedCoal_mem hz with h | h | h
    · exact Or.inl (Or.inl (Set.mem_singleton_iff.mpr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · intro hq
    rcases hq with (h | h) | h
    · rw [Set.mem_singleton_iff] at h
      subst q
      -- The constant point itself is obtained by equal epoch sizes.
      let c := twoEpochVector (1 / 2) 1 1
      refine ⟨normalize c, ⟨c, twoEpochVector_mem (by norm_num) one_pos one_pos, rfl⟩, ?_⟩
      rw [chart_twoEpoch_normalize (by norm_num) one_pos one_pos]
      apply Prod.ext <;> norm_num [chart, c, twoEpochVector]
    · obtain ⟨t, ht, a, b, ha, hb, hab, rfl⟩ := momentRegionOne_fan h
      exact fanOne_chart_mem ht ha hb hab
    · obtain ⟨t, ht, a, b, ha, hb, hab, rfl⟩ := momentRegionTwo_fan h
      exact fanTwo_chart_mem ht ha hb hab

private theorem chart_intrinsicInterior_one :
    chart '' intrinsicInterior ℝ (convexHull ℝ (normalizedCurveOne '' Set.Ioo 0 1)) =
      momentRegionOne := by
  rw [intrinsicInterior_chart]
  · have himage : chart '' (normalizedCurveOne '' Set.Ioo (0 : ℝ) 1) =
        momentCurveOne '' Set.Ioo 0 1 := by
      ext q
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, (chart_normalizedCurveOne ht).symm⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨normalizedCurveOne t, ⟨t, ht, rfl⟩, chart_normalizedCurveOne ht⟩
    rw [chart_convexHull, himage, momentCurveOne_interior]
    · rintro _ ⟨t, ht, rfl⟩
      exact normalizedCurveOne_mass ht
    · rintro _ ⟨t, ht, rfl⟩
      exact normalizedCurveOne_pos ht 0
  · rw [affineSpan_convexHull, affineSpan_normalizedCurveOne]
  · intro v hv
    exact convexHull_zero_pos (fun _ h => by
      obtain ⟨t, ht, rfl⟩ := h
      exact normalizedCurveOne_pos ht 0) hv

private theorem chart_intrinsicInterior_two :
    chart '' intrinsicInterior ℝ (convexHull ℝ (normalizedCurveTwo '' Set.Ioo 0 1)) =
      momentRegionTwo := by
  rw [intrinsicInterior_chart]
  · have himage : chart '' (normalizedCurveTwo '' Set.Ioo (0 : ℝ) 1) =
        momentCurveTwo '' Set.Ioo 0 1 := by
      ext q
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, (chart_normalizedCurveTwo ht).symm⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨normalizedCurveTwo t, ⟨t, ht, rfl⟩, chart_normalizedCurveTwo ht⟩
    rw [chart_convexHull, himage, momentCurveTwo_interior]
    · rintro _ ⟨t, ht, rfl⟩
      exact normalizedCurveTwo_mass ht
    · rintro _ ⟨t, ht, rfl⟩
      exact normalizedCurveTwo_pos ht 0
  · rw [affineSpan_convexHull, affineSpan_normalizedCurveTwo]
  · intro v hv
    exact convexHull_zero_pos (fun _ h => by
      obtain ⟨t, ht, rfl⟩ := h
      exact normalizedCurveTwo_pos ht 0) hv

private lemma normalizedCoal_pos_mass {z : V3} (hz : z ∈ normalize '' coalSet 4 2) :
    (∀ i, 0 < z i) ∧ z ∈ massPlane := by
  obtain ⟨c, ⟨h, rfl⟩, rfl⟩ := hz
  exact normalize_pos_sum (by decide) (coalVector_pos (n := 4) h (by decide))

private lemma curveOneHull_pos_mass {z : V3}
    (hz : z ∈ convexHull ℝ (normalizedCurveOne '' Set.Ioo 0 1)) :
    0 < z 0 ∧ z ∈ massPlane := by
  refine ⟨convexHull_zero_pos (fun _ h => by
    obtain ⟨t, ht, rfl⟩ := h
    exact normalizedCurveOne_pos ht 0) hz, ?_⟩
  exact convexHull_min (fun _ h => by
    obtain ⟨t, ht, rfl⟩ := h
    exact normalizedCurveOne_mass ht) massPlane.convex hz

private lemma curveTwoHull_pos_mass {z : V3}
    (hz : z ∈ convexHull ℝ (normalizedCurveTwo '' Set.Ioo 0 1)) :
    0 < z 0 ∧ z ∈ massPlane := by
  refine ⟨convexHull_zero_pos (fun _ h => by
    obtain ⟨t, ht, rfl⟩ := h
    exact normalizedCurveTwo_pos ht 0) hz, ?_⟩
  exact convexHull_min (fun _ h => by
    obtain ⟨t, ht, rfl⟩ := h
    exact normalizedCurveTwo_mass ht) massPlane.convex hz

private lemma eq_of_chart_eq {v w : V3} (hvm : v ∈ massPlane) (hwm : w ∈ massPlane)
    (hv0 : 0 < v 0) (hw0 : 0 < w 0) (hchart : chart v = chart w) : v = w := by
  let pv : positiveMassPlane := ⟨⟨v, hvm⟩, hv0⟩
  let pw : positiveMassPlane := ⟨⟨w, hwm⟩, hw0⟩
  have : chartEquiv pv = chartEquiv pw := Subtype.ext hchart
  have hp := chartEquiv.injective this
  exact congrArg (fun q : positiveMassPlane => (q.1 : V3)) hp

/-- For four lineages and two epochs the normalized coalescence image is exactly
`{(2/3,2/9,1/9)} ∪ relint(conv γ₁) ∪ relint(conv γ₂)`. Here `γ₁(t) = normalize(6,2t²,t⁵)`
and `γ₂(t) = normalize(6,2(1+t+t²),1+t+⋯+t⁵)` for `0 < t < 1` (Proposition 3). -/
theorem normalized_coal_four_two : normalize '' coalSet 4 2 =
    {(![2 / 3, 2 / 9, 1 / 9] : Fin 3 → ℝ)} ∪
      intrinsicInterior ℝ (convexHull ℝ ((fun t : ℝ => normalize ![6, 2 * t ^ 2, t ^ 5]) ''
        Set.Ioo 0 1)) ∪ intrinsicInterior ℝ (convexHull ℝ ((fun t : ℝ =>
          normalize ![6, 2 * (∑ j ∈ Finset.range 3, t ^ j), ∑ j ∈ Finset.range 6, t ^ j]) ''
            Set.Ioo 0 1)) := by
  let q0 : V3 := ![2 / 3, 2 / 9, 1 / 9]
  let C1 := intrinsicInterior ℝ (convexHull ℝ (normalizedCurveOne '' Set.Ioo (0 : ℝ) 1))
  let C2 := intrinsicInterior ℝ (convexHull ℝ (normalizedCurveTwo '' Set.Ioo (0 : ℝ) 1))
  let R : Set V3 := {q0} ∪ C1 ∪ C2
  change normalize '' coalSet 4 2 = R
  have hq0chart : chart q0 = (1, 1) := by norm_num [q0, chart]
  have hq0pm : 0 < q0 0 ∧ q0 ∈ massPlane := by
    constructor
    · norm_num [q0]
    · change ∑ i, q0 i = 1
      norm_num [q0, Fin.sum_univ_succ]
  have himage : chart '' R = chart '' (normalize '' coalSet 4 2) := by
    dsimp [R, C1, C2]
    rw [Set.image_union, Set.image_insert_eq,
      chart_intrinsicInterior_one, chart_intrinsicInterior_two, chart_normalizedCoal,
      hq0chart]
    rw [Set.singleton_union]
  ext z
  constructor
  · intro hz
    have hzpm := normalizedCoal_pos_mass hz
    have hzRchart : chart z ∈ chart '' R := by
      rw [himage]
      exact ⟨z, hz, rfl⟩
    obtain ⟨w, hwR, hwchart⟩ := hzRchart
    have hwpm : 0 < w 0 ∧ w ∈ massPlane := by
      rcases hwR with (rfl | hw) | hw
      · exact hq0pm
      · exact curveOneHull_pos_mass (intrinsicInterior_subset hw)
      · exact curveTwoHull_pos_mass (intrinsicInterior_subset hw)
    have : z = w := eq_of_chart_eq hzpm.2 hwpm.2 (hzpm.1 0) hwpm.1 hwchart.symm
    rwa [this]
  · intro hzR
    have hzpm : 0 < z 0 ∧ z ∈ massPlane := by
      rcases hzR with (rfl | hz) | hz
      · exact hq0pm
      · exact curveOneHull_pos_mass (intrinsicInterior_subset hz)
      · exact curveTwoHull_pos_mass (intrinsicInterior_subset hz)
    have hzchart : chart z ∈ chart '' (normalize '' coalSet 4 2) := by
      rw [← himage]
      exact ⟨z, hzR, rfl⟩
    obtain ⟨w, hw, hwchart⟩ := hzchart
    have hwpm := normalizedCoal_pos_mass hw
    have : z = w := eq_of_chart_eq hzpm.2 hwpm.2 hzpm.1 (hwpm.1 0) hwchart.symm
    rwa [this]

end Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
