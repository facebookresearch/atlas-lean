/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.ContractiveCycleShadowing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Metric
open scoped NNReal

namespace MathlibExtTest.Analysis.Numerical

open MathlibExt.Analysis.Numerical

-- The first step expands. The second is affine only inside the certified ball.
private noncomputable def localStep (i : ℕ) (x : ℝ) : ℝ :=
  if i = 0 then 2 * x else if |x| ≤ 2 then x / 4 + 1 / 2 else 2

private noncomputable def radius (i : ℕ) : ℝ≥0 := if i = 1 then 2 else 1

private noncomputable def gain (i : ℕ) : ℝ≥0 := if i = 0 then 2 else 1 / 4

private theorem localStep_lip (i : ℕ) (hi : i < 2) :
    LipschitzOnWith (gain i) (localStep i) (closedBall 0 (radius i)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl
  · norm_num [localStep, gain, Real.dist_eq, ← mul_sub, abs_mul]
  · norm_num [mem_closedBall, Real.dist_eq, radius] at hx hy
    norm_num [localStep, gain, hx, hy, Real.dist_eq, ← sub_div, abs_div]
    exact le_of_eq (by ring)

-- The return has fixed point 1 in the initial ball. Apply the certificate to a
-- general trajectory and identify the closed orbit by comparison with (1, 2, 1).
example (v : ℕ → ℝ) (hv : |v 0| ≤ 1) (hrec : ∀ i < 2, v (i + 1) = localStep i (v i)) :
    dist (v 1) 2 ≤ 4 * dist (v 0) (v 2) := by
  have step (i : ℕ) (hi : i < 2) :
      dist (localStep i 0) 0 + (gain i : ℝ) * radius i ≤ radius (i + 1) := by
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl <;> norm_num [gain, radius, Real.dist_eq, localStep]
  have prod : (∏ i ∈ Finset.range 2, gain i) < 1 := by
    rw [← NNReal.coe_lt_coe]
    norm_num [Finset.prod_range_succ, gain]
  obtain ⟨u, _, _, _, cert⟩ := exists_closed_orbit_of_ball_cycle localStep (fun _ => 0)
    radius gain 2 localStep_lip step (by norm_num [radius]) prod
  let w : ℕ → ℝ := fun i => if i = 1 then 2 else 1
  have hw (i : ℕ) (hi : i < 2) : w (i + 1) = localStep i (w i) := by
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl <;> norm_num [localStep, w]
  have hw1 : 2 = u 1 := (cert w (by norm_num [w, Real.dist_eq, radius]) hw).2 rfl 1 (by decide)
  have h := (cert v (by simpa [radius, Real.dist_eq] using hv) hrec).1 1 (by decide)
  rw [← hw1] at h
  norm_num [Finset.prod_range_succ, gain] at h
  exact h.trans (le_of_eq (by ring))

-- A second closed trajectory starts outside the initial ball.
example : localStep 1 (localStep 0 2) = 2 ∧ (2 : ℝ) ∉ closedBall 0 (radius 0) := by
  norm_num [localStep, mem_closedBall, Real.dist_eq, radius]

end MathlibExtTest.Analysis.Numerical
