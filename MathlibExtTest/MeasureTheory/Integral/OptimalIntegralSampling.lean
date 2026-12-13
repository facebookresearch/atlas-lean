/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Integral.OptimalIntegralSampling
import MathlibExt.Analysis.Integration.DarbouxIntegral
import MathlibExt.Analysis.StieltjesRSIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set Metric MeasureTheory intervalIntegral MathlibExt.Analysis.Integration

-- Lebl's quantifier order: one partition works for *every* choice of tags for this f and ε.
example {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : RiemannIntegrable f a b)
    {ε : ℝ} (hε : 0 < ε) : ∃ P : Partition a b, ∀ T : TaggedPartition a b, T.toPartition = P →
      |riemannIntegral f a b - riemannSum f T| < ε := by
  let I := riemannIntegral f a b
  let : Nonempty (Partition a b) := ⟨Partition.uniform hab 1 (by decide)⟩
  have hlo : I - ε < ⨆ P : Partition a b, lowerDarbouxSum f P := by
    change I - ε < lowerDarbouxIntegral f a b; rw [hf.2.2]; exact sub_lt_self _ hε
  have hhi : (⨅ P : Partition a b, upperDarbouxSum f P) < I + ε := lt_add_of_pos_right _ hε
  obtain ⟨L, hL⟩ := exists_lt_of_lt_ciSup hlo
  obtain ⟨U, hU⟩ := exists_lt_of_ciInf_lt hhi
  let P := L.common U
  refine ⟨P, fun T hT => ?_⟩
  have h₁ := (lowerDarbouxSum_le_and_upperDarbouxSum_le_of_isRefinement hf.1 hf.2.1
    (L.common_isRefinement_left U)).1
  have h₂ := (lowerDarbouxSum_le_and_upperDarbouxSum_le_of_isRefinement hf.1 hf.2.1
    (L.common_isRefinement_right U)).2
  have hcell (i : Fin T.n) : Icc (T.points i.castSucc) (T.points i.succ) ⊆ Icc a b :=
    Icc_subset_Icc (T.toPartition.points_mem_Icc _).1 (T.toPartition.points_mem_Icc _).2
  have hloT : lowerDarbouxSum f T.toPartition ≤ riemannSum f T :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (csInf_le (hf.1.mono (image_mono (hcell i))) ⟨_, T.tag_mem i, rfl⟩)
      (T.toPartition.succ_sub_castSucc_nonneg i)
  have hhiT : riemannSum f T ≤ upperDarbouxSum f T.toPartition :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (le_csSup (hf.2.1.mono (image_mono (hcell i))) ⟨_, T.tag_mem i, rfl⟩)
      (T.toPartition.succ_sub_castSucc_nonneg i)
  rw [hT] at hloT hhiT
  change |I - riemannSum f T| < ε
  exact abs_lt.mpr ⟨by linarith [hhiT.trans h₂], by linarith [h₁.trans hloT]⟩

-- On a dense sample set the optimal error is zero, without assuming the rule is linear.
example {S : Set ℝ} (hS : S ⊆ Icc 0 1) (hs : S.Nonempty) (hd : closure S = Icc 0 1) :
    ∃ A : (S → ℝ) → ℝ, ∀ f : ℝ → ℝ, LipschitzOnWith 1 f (Icc 0 1) →
      (∫ t in (0 : ℝ)..1, f t) = A (fun t => f t) := by
  obtain ⟨A, hA⟩ := (isLeast_integral_sampling_error zero_le_one hs hS).1
  have hzero : (∫ t in (0 : ℝ)..1, infDist t S) = 0 := by
    calc
      _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
        apply integral_congr; rw [uIcc_of_le zero_le_one]
        intro t ht; exact (infDist_zero_of_mem_closure (hd ▸ ht))
      _ = 0 := by simp
  refine ⟨A, fun f hf => ?_⟩
  have h := hA f hf
  rw [hzero, abs_nonpos_iff, sub_eq_zero] at h
  exact h

-- Reading the two endpoints of [0,2] has exact worst-case error one: the distance to the
-- sample set rises linearly to one at the midpoint, then falls linearly back to zero.
example : let S : Set ℝ := {0, 2}
    IsLeast {e : ℝ | ∃ A : (S → ℝ) → ℝ, ∀ f : ℝ → ℝ, LipschitzOnWith 1 f (Icc 0 2) →
      |(∫ x in (0 : ℝ)..2, f x) - A (fun y => f y)| ≤ e} 1 := by
  intro S
  have h₀ : (0 : ℝ) ∈ S := by simp [S]
  have h₂ : (2 : ℝ) ∈ S := by simp [S]
  have hS : S ⊆ Icc 0 2 := by rintro x (rfl | hx) <;> simp_all [S, mem_Icc]
  have hr := isLeast_integral_sampling_error (by norm_num : (0 : ℝ) ≤ 2) ⟨0, h₀⟩ hS
  have hmin (x : ℝ) : infDist x S = min (dist x 0) (dist x 2) := by
    refine le_antisymm (le_min (infDist_le_dist_of_mem h₀) (infDist_le_dist_of_mem h₂)) ?_
    apply (le_infDist ⟨0, h₀⟩).mpr
    rintro y (rfl | hy)
    · exact min_le_left _ _
    · rw [mem_singleton_iff.mp hy]; exact min_le_right _ _
  have hleft : (∫ x in (0 : ℝ)..1, infDist x S) = ∫ x in (0 : ℝ)..1, x := by
    apply integral_congr; rw [uIcc_of_le zero_le_one]; intro x hx
    change infDist x S = x
    rw [hmin, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hx.1,
      abs_of_nonpos (by linarith [hx.2] : x - 2 ≤ 0), min_eq_left (by linarith [hx.2])]
  have hright : (∫ x in (1 : ℝ)..2, infDist x S) = ∫ x in (1 : ℝ)..2, 2 - x := by
    apply integral_congr; rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]; intro x hx
    change infDist x S = 2-x
    rw [hmin, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hx.1] : 0 ≤ x),
      abs_of_nonpos (sub_nonpos.mpr hx.2), min_eq_right (by linarith [hx.1])]; ring
  have hc := (lipschitz_infDist_pt S).continuous
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 2),
    hleft, hright] at hr
  have hI : IntervalIntegrable (fun x : ℝ => x) volume 1 2 := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hI] at hr
  norm_num [integral_id, intervalIntegral.integral_const, smul_eq_mul] at hr
  exact hr

-- On [0,1], the tolerance 1/4 forces both the midpoint and the unbiased rule A(v)=v.
example {c : ℝ} (hc : c ∈ Icc 0 1) (A : ℝ → ℝ) :
    (∀ f : ℝ → ℝ, LipschitzOnWith 1 f (Icc 0 1) → |(∫ t in (0 : ℝ)..1, f t) - A (f c)| ≤ 1 / 4) ↔
      c = 1 / 2 ∧ A = id := by
  rw [one_sample_integral_error_iff hc A]
  norm_num
  constructor
  · intro h
    have h0 := h 0
    have hsq : (c - 1 / 2) ^ 2 = 0 := by nlinarith [abs_nonneg (0 - A 0), sq_nonneg (c - 1 / 2)]
    have hc' : c = 1 / 2 := by nlinarith [sq_eq_zero_iff.mp hsq]
    refine ⟨hc', ?_⟩; funext v
    have hv := h v; rw [hc'] at hv
    simp at hv; exact (sub_eq_zero.mp hv).symm
  · rintro ⟨rfl, rfl⟩ v; simp

-- An endpoint sample cannot guarantee the midpoint tolerance, whatever the estimator.
example : ¬ ∃ A : ℝ → ℝ, ∀ f : ℝ → ℝ, LipschitzOnWith 1 f (Icc 0 1) →
    |(∫ t in (0 : ℝ)..1, f t) - A (f 0)| ≤ 1 / 4 := by
  rintro ⟨A, h⟩
  have hc : (0 : ℝ) ∈ Icc 0 1 := by norm_num [mem_Icc]
  have he := (one_sample_integral_error_iff hc A).mp h 0
  norm_num at he; linarith [abs_nonneg (A 0)]
