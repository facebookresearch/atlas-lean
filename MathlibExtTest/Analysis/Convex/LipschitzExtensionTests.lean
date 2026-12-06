/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.LipschitzExtension

/-! # Tests for the convex Lipschitz extension -/

open scoped NNReal

private theorem interval_extension :
    let s := Set.Icc (0 : ℝ) 1
    let f (x : ℝ) := x + 2
    let g (x : ℝ) := sInf ((fun y ↦ f y + ((1 : ℝ≥0) : ℝ) * ‖x - y‖) '' s)
    ConvexOn ℝ Set.univ g ∧ LipschitzWith 1 g ∧ Continuous g ∧
      g 0 = 2 ∧ g 1 = 3 ∧ g 2 = 4 ∧ ∀ x, 2 ≤ g x := by
  intro s f g
  have hzero : 0 ∈ s := by norm_num [s]
  have hone : 1 ∈ s := by norm_num [s]
  have hconv : ConvexOn ℝ s f := (convexOn_id (convex_Icc (0 : ℝ) 1)).add_const 2
  have htwo (x : ℝ) (hx : x ∈ s) : 2 ≤ f x := le_add_of_nonneg_left (Set.mem_Icc.mp hx).1
  have hnonneg (x : ℝ) (hx : x ∈ s) : 0 ≤ f x := (by norm_num : (0 : ℝ) ≤ 2).trans (htwo x hx)
  have hlip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp [f, Real.dist_eq]
  obtain ⟨hc, hL, hcont, heq, hlower⟩ :=
    hconv.lipschitz_extension ⟨0, hzero⟩ hnonneg hlip.lipschitzOnWith
  refine ⟨hc, hL, hcont, ?_, ?_, ?_, hlower 2 htwo⟩
  · exact (heq hzero).trans (zero_add 2)
  · exact (heq hone).trans (show f 1 = 3 by norm_num [f])
  · have hterm (y : ℝ) (hy : y ∈ s) : f y + ((1 : ℝ≥0) : ℝ) * ‖2 - y‖ = 4 := by
      have hy₂ : y ≤ 2 := (Set.mem_Icc.mp hy).2.trans (by norm_num)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy₂), NNReal.coe_one, one_mul]
      dsimp [f]
      linarith
    have himage : (fun y ↦ f y + ((1 : ℝ≥0) : ℝ) * ‖2 - y‖) '' s = {4} := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact Set.mem_singleton_iff.mpr (hterm y hy)
      · intro hz
        exact ⟨0, hzero, (hterm 0 hzero).trans (Set.mem_singleton_iff.mp hz).symm⟩
    change sInf _ = _
    rw [himage, csInf_singleton]

private theorem zero_lipschitz_extension :
    let g (x : ℝ) :=
      sInf ((fun y ↦ (2 : ℝ) + ((0 : ℝ≥0) : ℝ) * ‖x - y‖) '' Set.Icc (0 : ℝ) 1)
    LipschitzWith 0 g ∧ g 2 = 2 := by
  intro g
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun _ ↦ (2 : ℝ)) :=
    convexOn_const _ (convex_Icc _ _)
  have hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ (2 : ℝ) := fun _ _ ↦ by norm_num
  obtain ⟨_, hlip, _, heq, _⟩ := hconv.lipschitz_extension (K := 0) ⟨0, hzero⟩
    hnonneg (LipschitzWith.const 2).lipschitzOnWith
  have hglobal : LipschitzWith 0 g := hlip
  have hdist := hglobal.dist_le_mul 2 0
  rw [NNReal.coe_zero, zero_mul] at hdist
  have hsame : g 2 = g 0 := dist_eq_zero.mp (le_antisymm hdist dist_nonneg)
  exact ⟨hlip, hsame.trans (heq hzero)⟩

private theorem no_convex_extension_of_tent :
    let s := Set.Icc (-1 : ℝ) 1
    let f (x : ℝ) := 1 - |x|
    Convex ℝ s ∧ s.Nonempty ∧ (∀ x ∈ s, 0 ≤ f x) ∧ LipschitzOnWith 1 f s ∧
      ¬ ∃ g : ℝ → ℝ, ConvexOn ℝ Set.univ g ∧ Set.EqOn g f s := by
  intro s f
  have hleft : -1 ∈ s := by norm_num [s]
  have hzero : 0 ∈ s := by norm_num [s]
  have hright : 1 ∈ s := by norm_num [s]
  refine ⟨convex_Icc _ _, ⟨0, hzero⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact sub_nonneg.mpr (abs_le.mpr (Set.mem_Icc.mp hx))
  · apply (LipschitzWith.of_le_add_mul 1 ?_).lipschitzOnWith
    intro x y
    have h := abs_sub_le y x (0 : ℝ)
    simp only [sub_zero, abs_sub_comm y x] at h
    simp only [f, NNReal.coe_one, one_mul, Real.dist_eq]
    linarith only [h]
  · rintro ⟨g, hg, heq⟩
    have hmid := hg.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
    have hcenter : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by
      norm_num [smul_eq_mul]
    rw [hcenter, heq hzero, heq hleft, heq hright] at hmid
    norm_num [f, smul_eq_mul] at hmid
