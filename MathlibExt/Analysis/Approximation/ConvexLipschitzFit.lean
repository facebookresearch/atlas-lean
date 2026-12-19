/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# Convex Lipschitz fitting of interval observations

Choose a line through each lower endpoint that stays below all upper endpoints.
Upper endpoints to the left give lower bounds on its slope, and those to the right give
upper bounds. The chord test makes these bounds compatible. A common slope bound controls
the resulting supremum of lines even away from the observations.
-/

public section

namespace MathlibExt.Analysis.Approximation

open scoped NNReal

/-- A family of interval observations `L i ≤ f (x i) ≤ U i` on the real line admits a
convex `K`-Lipschitz fit on the whole line if and only if each lower endpoint is below
or on every upper endpoint's `K`-Lipschitz cone and below or on every chord between
upper endpoints strictly bracketing its abscissa. The family may be infinite or empty,
and the pair test includes equal abscissae. No slopes are supplied as data. -/
theorem exists_convex_lipschitz_fit_iff {I : Type*} (x L U : I → ℝ) (K : ℝ≥0) :
    (∃ f : ℝ → ℝ, ConvexOn ℝ Set.univ f ∧ LipschitzWith K f ∧
      ∀ i, L i ≤ f (x i) ∧ f (x i) ≤ U i) ↔
    (∀ j i, L j - U i ≤ K * |x j - x i|) ∧
    ∀ i j k, x i < x j → x j < x k →
      (L j - U i) / (x j - x i) ≤ (U k - L j) / (x k - x j) := by
  constructor
  · rintro ⟨f, hc, hl, h⟩
    constructor
    · intro j i
      have hdist := hl.dist_le_mul (x j) (x i)
      rw [Real.dist_eq, Real.dist_eq] at hdist
      exact (sub_le_sub (h j).1 (h i).2).trans ((le_abs_self _).trans hdist)
    · intro i j k hij hjk
      refine le_trans (div_le_div_of_nonneg_right (sub_le_sub (h j).1 (h i).2)
        (sub_nonneg.mpr hij.le)) ?_
      refine (hc.slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) hij hjk).trans ?_
      exact div_le_div_of_nonneg_right (sub_le_sub (h k).2 (h j).1) (sub_nonneg.mpr hjk.le)
  · rintro ⟨cone, chord⟩
    rcases isEmpty_or_nonempty I with he | hn
    · refine ⟨fun _ => 0, convexOn_const _ convex_univ, ?_, fun i => isEmptyElim i⟩
      exact LipschitzWith.of_dist_le_mul fun s t => by
        rw [dist_self]
        exact mul_nonneg K.coe_nonneg dist_nonneg
    have supports (j : I) : ∃ m : ℝ, |m| ≤ K ∧ ∀ i, L j + m * (x i - x j) ≤ U i := by
      let A := {a : ℝ | a = -(K : ℝ) ∨ ∃ i, x i < x j ∧ a = (L j - U i) / (x j - x i)}
      have seed : -(K : ℝ) ∈ A := Or.inl rfl
      have bound : (K : ℝ) ∈ upperBounds A := by
        rintro a (rfl | ⟨i, hi, rfl⟩)
        · exact neg_le_self K.coe_nonneg
        apply (div_le_iff₀ (sub_pos.mpr hi)).mpr
        simpa only [abs_of_pos (sub_pos.mpr hi)] using cone j i
      refine ⟨sSup A, abs_le.mpr ⟨le_csSup ⟨_, bound⟩ seed, csSup_le ⟨_, seed⟩ bound⟩, ?_⟩
      intro k
      rcases lt_trichotomy (x k) (x j) with hk | hk | hk
      · have hmem : (L j - U k) / (x j - x k) ∈ A := Or.inr ⟨k, hk, rfl⟩
        have h := (div_le_iff₀ (sub_pos.mpr hk)).mp (le_csSup ⟨_, bound⟩ hmem)
        linarith
      · have h := cone j k
        rw [hk, sub_self, abs_zero, mul_zero] at h
        rw [hk, sub_self, mul_zero, add_zero]
        exact sub_nonpos.mp h
      · have h : sSup A ≤ (U k - L j) / (x k - x j) := by
          apply csSup_le ⟨_, seed⟩
          rintro a (rfl | ⟨i, hi, rfl⟩)
          · apply (le_div_iff₀ (sub_pos.mpr hk)).mpr
            have hk' := cone j k
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hk)] at hk'
            linarith
          exact chord i j k hi hk
        linarith [(le_div_iff₀ (sub_pos.mpr hk)).mp h]
    choose m hm hu using supports
    let line (i : I) (t : ℝ) := L i + m i * (t - x i)
    have change_le (i : I) (s t : ℝ) : line i s ≤ line i t + K * dist s t := by
      rw [Real.dist_eq]
      have h := mul_le_mul_of_nonneg_right (hm i) (abs_nonneg (s - t))
      rw [← abs_mul] at h
      unfold line
      linarith [(le_abs_self _).trans h]
    let f (t : ℝ) := ⨆ i, line i t
    have le_f (i : I) (t : ℝ) : line i t ≤ f t := by
      apply le_ciSup (f := fun j => line j t) _ i
      refine ⟨U i + K * dist t (x i), ?_⟩
      rintro _ ⟨j, rfl⟩
      exact (change_le j t (x i)).trans (add_le_add_left (hu j i) _)
    refine ⟨f, ⟨convex_univ, ?_⟩, LipschitzWith.of_le_add_mul K ?_, ?_⟩
    · intro s _ t _ a b ha hb hab
      simp only [smul_eq_mul]
      apply ciSup_le
      intro i
      have affine : line i (a * s + b * t) = a * line i s + b * line i t := by
        unfold line
        linarith only [congrArg (fun u => u * (L i - m i * x i)) hab]
      rw [affine]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_f i s) ha)
        (mul_le_mul_of_nonneg_left (le_f i t) hb)
    · intro s t
      exact ciSup_le fun i => (change_le i s t).trans (add_le_add_left (le_f i t) _)
    · intro i
      exact ⟨by simpa [line] using le_f i (x i), ciSup_le fun j => hu j i⟩

end MathlibExt.Analysis.Approximation
