/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.ParaboloidHull
import Mathlib.Analysis.Convex.Mul

open Set ParaboloidHull

-- Exercise 8.1.15 itself is about the strict inequality, not the hull of the graph.
example : Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 < p.2} := by
  simpa only [mem_univ, true_and] using (Even.convexOn_pow (𝕜 := ℝ) even_two).convex_strict_epigraph

-- A chord above x=3 with horizontal half-displacement 2 has midpoint height 13.
example : midpoint ℝ ((1, 1) : ℝ × ℝ) (5, 25) = (3, 13) := by
  convert midpoint_graph (3 : ℝ) 2 using 1 <;> norm_num [Real.norm_eq_abs]

-- Recover both directions for the ordinary convex hull, without taking its closure.
example (x t : ℝ) : (x, t) ∈ convexHull ℝ (range (fun u : ℝ => (u, u ^ 2))) ↔ x ^ 2 ≤ t := by
  have H := convexHull_graph (E := ℝ)
  simpa only [Real.norm_eq_abs, sq_abs, Set.mem_ofPred_eq] using Set.ext_iff.mp H (x, t)

-- On the parabola the point is exposed; directly above it the point is not even extreme.
example : let K := {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2}
    ((2, 4) : ℝ × ℝ) ∈ K.exposedPoints ℝ ∧ ((2, 5) : ℝ × ℝ) ∉ K.extremePoints ℝ := by
  intro K
  obtain ⟨hexp, hext⟩ := exposed_and_extreme (E := ℝ)
  simp only [Real.norm_eq_abs, sq_abs] at hexp hext
  change (2, 4) ∈ ({p : ℝ × ℝ | p.1 ^ 2 ≤ p.2}).exposedPoints ℝ ∧
    (2, 5) ∉ ({p : ℝ × ℝ | p.1 ^ 2 ≤ p.2}).extremePoints ℝ
  rw [hexp, hext]; constructor
  · exact ⟨2, by norm_num⟩
  · rintro ⟨u, hu⟩; have h₁ := congrArg Prod.fst hu; have h₂ := congrArg Prod.snd hu
    change u = 2 at h₁; change u ^ 2 = 5 at h₂; norm_num [h₁] at h₂
