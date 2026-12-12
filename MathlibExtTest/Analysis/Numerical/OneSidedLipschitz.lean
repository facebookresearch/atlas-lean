/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.OneSidedLipschitz

/-! Tests for the time domain, witness and sharpness of one-sided Lipschitz bounds. -/

namespace MathlibExt.Analysis.Numerical

open scoped NNReal

private abbrev State := EuclideanSpace ℝ (Fin 1)

-- A uniform spatial Lipschitz constant gives the existential condition without imposing
-- continuity in time.
example (x₀ : ℝ) (L : ℝ≥0) (f : ℝ → State → State) (hf : ∀ x ≥ x₀, LipschitzWith L (f x)) :
    IsOneSidedLipschitz x₀ f :=
  ⟨fun _ ↦ L, oneSidedLipschitzWith_of_lipschitzWith (L := fun _ ↦ L) hf⟩

-- The field grows with time: there is a time-dependent witness, but no constant witness.
example (x₀ : ℝ) : IsOneSidedLipschitz x₀ (fun x (u : State) ↦ x • u) ∧
    ¬ ∃ c : ℝ, OneSidedLipschitzWith (fun _ ↦ c) x₀ (fun x (u : State) ↦ x • u) := by
  constructor
  · exact ⟨id, (oneSidedLipschitzWith_smul_iff (by decide) id).mpr fun _ _ ↦ le_rfl⟩
  · rintro ⟨c, hc⟩
    let t := max x₀ (c + 1)
    have ht : t ≤ c := (oneSidedLipschitzWith_smul_iff (by decide) id).mp hc t (le_max_left _ _)
    exact (not_lt_of_ge ht) ((lt_add_one c).trans_le (le_max_right _ _))

-- Values strictly before the cutoff do not matter. An expansion exactly at the cutoff does.
example (x₀ : ℝ) :
    OneSidedLipschitzWith (fun _ ↦ -1) x₀
      (fun x (u : State) ↦ (if x < x₀ then (1 : ℝ) else -1) • u) ∧
    ¬ OneSidedLipschitzWith (fun _ ↦ -1) x₀
      (fun x (u : State) ↦ (if x ≤ x₀ then (1 : ℝ) else -1) • u) := by
  constructor
  · apply (oneSidedLipschitzWith_smul_iff (by decide) _).mpr
    intro x hx
    simp [not_lt.mpr hx]
  · intro h
    have hx := (oneSidedLipschitzWith_smul_iff (by decide) _).mp h x₀ le_rfl
    norm_num at hx

-- In dimension zero every pair coincides; there is no least real coefficient.
example (x₀ : ℝ) (ν : ℝ → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)) :
    OneSidedLipschitzWith ν x₀ f := by
  apply oneSidedLipschitzWith_iff.mpr
  intro x _ u v
  rw [Subsingleton.elim u v]
  simp

-- A contracting dilation can have a gap of twice any prescribed rate between its least
-- ordinary constant and its least one-sided coefficient.
example (x₀ : ℝ) (c K : ℝ≥0) :
    (LipschitzWith K (fun u : State ↦ (-(c : ℝ)) • u) ↔ c ≤ K) ∧
    (∀ ν : ℝ → ℝ, OneSidedLipschitzWith ν x₀ (fun _ (u : State) ↦ (-(c : ℝ)) • u) ↔
      ∀ x ≥ x₀, -(c : ℝ) ≤ ν x) ∧
    IsDissipativeSystem x₀ (fun _ (u : State) ↦ (-(c : ℝ)) • u) := by
  have h (ν : ℝ → ℝ) := oneSidedLipschitzWith_smul_iff (m := 1) (x₀ := x₀) (ν := ν)
    (by decide) (fun _ ↦ -(c : ℝ))
  refine ⟨⟨?_, ?_⟩, h, ?_⟩
  · intro hK
    let e : State := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    have hd := hK.dist_le_mul e 0
    simpa [dist_eq_norm, norm_smul, he] using hd
  · intro hK
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simp only [dist_eq_norm, ← smul_sub, norm_smul, norm_neg, Real.norm_of_nonneg c.coe_nonneg]
    exact mul_le_mul_of_nonneg_right (show (c : ℝ) ≤ K from hK) (norm_nonneg _)
  · exact ((h (fun _ ↦ -(c : ℝ))).mpr (fun _ _ ↦ le_rfl)).isDissipativeSystem
      (fun _ _ ↦ neg_nonpos.mpr c.coe_nonneg)

-- Even one time slice can rule out every coefficient: the quadratic radial field has
-- unbounded slope along a ray. A coefficient chosen separately for each pair would miss this.
example (x₀ : ℝ) : ¬ IsOneSidedLipschitz x₀ (fun _ (u : State) ↦ ‖u‖ • u) := by
  rintro ⟨ν, hν⟩
  let e : State := EuclideanSpace.single 0 1
  let r := |ν x₀| + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hνr : ν x₀ < r := (le_abs_self _).trans_lt (lt_add_one _)
  have he : ‖e‖ = 1 := by simp [e]
  have hw : ‖r • e‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, he, mul_one]
  have h := oneSidedLipschitzWith_iff.mp hν x₀ le_rfl (r • e) 0
  simp only [norm_zero, smul_zero, sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hw] at h
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right hνr (sq_pos_of_pos hr))

end MathlibExt.Analysis.Numerical
