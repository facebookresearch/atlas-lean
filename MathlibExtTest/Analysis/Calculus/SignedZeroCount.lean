/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.SignedZeroCount
import MathlibExt.Analysis.Calculus.DerivSignNearPoint
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set Filter MathlibExt.Analysis.Calculus
open scoped Topology

-- Jiří Lebl, Basic Analysis I, v6.3, §4.1, Exercise 4.1.16, p. 161: signs on the two sides of
-- an interior zero at which the derivative is positive. The open interval contains the disk used.
example {f : ℝ → ℝ} {a b c d : ℝ} (hc : c ∈ Ioo a b) (hz : f c = 0)
    (hf : HasDerivWithinAt f d (Ioo a b) c) (hd : 0 < d) :
    ∃ δ > 0, Ioo (c - δ) (c + δ) ⊆ Ioo a b ∧
      (∀ x ∈ Ioo (c - δ) c, f x < 0) ∧ (∀ x ∈ Ioo c (c + δ), 0 < f x) := by
  obtain ⟨hr, hl⟩ := eventually_lt_of_hasDerivAt_pos (hf.hasDerivAt (Ioo_mem_nhds hc.1 hc.2)) hd
  rw [hz] at hr hl
  obtain ⟨u, hcu, hup⟩ := (nhdsGT_basis c).eventually_iff.mp hr
  obtain ⟨l, hlc, hlo⟩ := (nhdsLT_basis c).eventually_iff.mp hl
  let δ := min (min (c - l) (u - c)) (min (c - a) (b - c))
  have h₁ := (min_le_left _ _ : δ ≤ _)
  have h₂ := (min_le_right _ _ : δ ≤ _)
  refine ⟨δ, lt_min (lt_min (sub_pos.mpr hlc) (sub_pos.mpr hcu))
    (lt_min (sub_pos.mpr hc.1) (sub_pos.mpr hc.2)), ?_, ?_, ?_⟩
  · exact Ioo_subset_Ioo (by linarith [h₂.trans (min_le_left _ _)])
      (by linarith [h₂.trans (min_le_right _ _)])
  · exact fun x hx => hlo ⟨by linarith [hx.1, h₁.trans (min_le_left _ _)], hx.2⟩
  · exact fun x hx => hup ⟨hx.1, by linarith [hx.2, h₁.trans (min_le_right _ _)]⟩

-- A nonlinear example with three crossings. All three count: the middle one contributes −1.
example : let f (x : ℝ) := x * (x - 1) * (x + 1)
    ∃ Z : Finset ℝ, Z = {-1, 0, 1} ∧
      ∑ x ∈ Z, (if 0 < deriv f x then (1 : ℤ) else -1) = 1 := by
  intro f
  have hroot (x : ℝ) : f x = 0 ↔ x = -1 ∨ x = 0 ∨ x = 1 := by
    simp only [f, mul_eq_zero, sub_eq_zero]; grind
  have hd (x : ℝ) : deriv f x = 3 * x ^ 2 - 1 := by
    have h : HasDerivAt f (((x - 1) + x) * (x + 1) + x * (x - 1)) x := by
      simpa only [f, Pi.mul_def, one_mul, mul_one, id_eq] using
        (((hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const 1)).mul
          ((hasDerivAt_id x).add_const 1))
    rw [h.deriv]; ring
  have hc : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨Z, hZ, hcount⟩ := Real.exists_finset_signed_zero_count (a := -2) (b := 2)
    (by norm_num) hc.continuousOn (by norm_num [f]) (by norm_num [f]) (by
      intro x hx hz; rcases (hroot x).mp hz with rfl | rfl | rfl <;> norm_num [hd])
  refine ⟨Z, ?_, by norm_num [f] at hcount ⊢; exact hcount⟩
  ext x; rw [hZ, hroot]; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact And.right
  · rintro (rfl | rfl | rfl) <;> norm_num [mem_Icc]

-- When both endpoints have the same value, crossings of a regular level occur in equal numbers
-- in the two directions, even if the function is not differentiable away from that level.
example {f : ℝ → ℝ} {a b v : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (he : f a = f b) (hne : f a ≠ v) (hreg : ∀ x ∈ Icc a b, f x = v → deriv f x ≠ 0) :
    ∃ Z : Finset ℝ, (∀ x, x ∈ Z ↔ x ∈ Icc a b ∧ f x = v) ∧
      (Z.filter fun x => 0 < deriv f x).card = (Z.filter fun x => deriv f x < 0).card := by
  obtain ⟨Z, hZ, h⟩ := Real.exists_finset_signed_zero_count (f := fun x => f x - v) hab
    (hc.sub continuousOn_const) (sub_ne_zero.mpr hne) (sub_ne_zero.mpr (he ▸ hne)) (by
      intro x hx hz; rw [deriv_sub_const]; exact hreg x hx (sub_eq_zero.mp hz))
  have hh (x : ℝ) : x ∈ Z ↔ x ∈ Icc a b ∧ f x = v := by simpa [sub_eq_zero] using hZ x
  refine ⟨Z, hh, ?_⟩
  simp only [deriv_sub_const, he, sub_self] at h
  rw [Finset.sum_ite] at h
  have herr : (Z.filter fun x => ¬ 0 < deriv f x) = Z.filter fun x => deriv f x < 0 := by
    ext x; simp only [Finset.mem_filter, not_lt]
    apply and_congr_right; intro hx
    exact ⟨fun hle => lt_of_le_of_ne hle (hreg x ((hh x).mp hx).1 ((hh x).mp hx).2), le_of_lt⟩
  rw [herr] at h
  simp at h; omega

-- Without regularity, a crossing may have zero derivative: x³ crosses upwards at zero.
example : ¬ ∃ Z : Finset ℝ, (∀ x, x ∈ Z ↔ x ∈ Icc (-1 : ℝ) 1 ∧ x ^ 3 = 0) ∧
    ∑ x ∈ Z, (if 0 < deriv (fun t : ℝ => t ^ 3) x then (1 : ℤ) else -1) = 1 := by
  rintro ⟨Z, hZ, h⟩
  have hsingle : Z = {0} := by ext x; rw [hZ]; simp [mem_Icc]; grind
  rw [hsingle, Finset.sum_singleton] at h
  norm_num [deriv_pow] at h
