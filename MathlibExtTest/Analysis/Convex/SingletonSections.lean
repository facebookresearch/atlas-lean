/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.SingletonSections

open Set Metric SingletonConvexSections

-- Lebl II Exercise 8.1.18, p. 19: a point off the vertical axis must have positive height.
example (K : Set (ℝ × ℝ)) (hc : Convex ℝ K) (hs : {x : ℝ | (x, 0) ∈ K} = {0})
    (ha : (0, 1) ∈ K) (hb : (1, 1) ∈ K) {x y : ℝ} (hm : (x, y) ∈ K) (hx : x ≠ 0) : 0 < y :=
  (supporting_level hc hs zero_lt_one ha hb zero_ne_one _ hm).2
    (fun he => hx (congrArg Prod.fst he))

-- When the singleton level is crossed, a tilted graph is allowed, and its slope is forced.
private def line : Set (ℝ × ℝ) := {p | p.1 = 2 * p.2 + 1}

private theorem line_convex : Convex ℝ line := by
  intro p hp q hq a b _ _ hab
  change a * p.1 + b * q.1 = 2 * (a * p.2 + b * q.2) + 1
  change p.1 = 2 * p.2 + 1 at hp; change q.1 = 2 * q.2 + 1 at hq
  rw [hp, hq]; linear_combination hab

example : ∃ v : ℝ, v = 2 ∧ line = {p | p.2 ∈ Prod.snd '' line ∧ p.1 = 1 + p.2 * v} := by
  have hs : {x : ℝ | (x, 0) ∈ line} = {1} := by ext z; simp [line]
  have hlo : ((-1 : ℝ), (-1 : ℝ)) ∈ line := by norm_num [line]
  have hhi : ((3 : ℝ), (1 : ℝ)) ∈ line := by norm_num [line]
  obtain ⟨v, hv, -⟩ := existsUnique_affine_graph line_convex hs hlo hhi (by norm_num) one_pos
  have h : (3 : ℝ) = 1 + (1 - 0 : ℝ) • v :=
    ((hv ▸ hhi) : ((3 : ℝ), (1 : ℝ)) ∈ {p | p.2 ∈ Prod.snd '' line ∧
      p.1 = 1 + (p.2 - 0) • v}).2
  simp only [sub_zero, one_smul] at h
  exact ⟨v, by linarith, by simpa only [sub_zero, smul_eq_mul] using hv⟩

-- Width grows exactly linearly on the cone 0 ≤ x ≤ t; the comparison constant is attained.
private def wedge : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2}

private theorem wedge_convex : Convex ℝ wedge := by
  intro p hp q hq a b ha hb _
  exact ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
    add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)⟩

example : (1 / 2 : ℝ) * diam (Icc (0 : ℝ) 2) ≤ diam (Icc (0 : ℝ) 1) ∧
    (1 / 2 : ℝ) * diam (Icc (0 : ℝ) 2) = diam (Icc (0 : ℝ) 1) := by
  have H := diameter_comparison wedge_convex (show ((0 : ℝ), (0 : ℝ)) ∈ wedge by simp [wedge])
    (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num) (isBounded_Icc (0 : ℝ) 1)
  have hf (t : ℝ) : {z : ℝ | (z, t) ∈ wedge} = Icc 0 t := rfl
  exact ⟨by simpa only [hf, sub_zero] using H.2, by norm_num [Real.diam_Icc]⟩
