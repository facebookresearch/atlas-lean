/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.InactivationPrincipleControl
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests for absolute-work torque control -/

@[expose] public section

open AbsoluteWorkControl Set

-- Opposite joint powers do not cancel: the total absolute power is 12, not zero.
example : hamiltonian 2 ![-3, 2] ![1, 2] ![3, 4] (fun _ => ![1, 2]) (fun _ => 5) ![2, 3] =
    -22 := by
  norm_num [hamiltonian, smoothPart, Fin.sum_univ_two]

-- At the threshold, zero and a positive torque can tie for a linear smooth part.
example : IsMaxOn (fun v : ℝ => 2 * v - 2 * |v|) (Icc (-1) 1) 0 ∧
    IsMaxOn (fun v : ℝ => 2 * v - 2 * |v|) (Icc (-1) 1) 1 := by
  constructor <;> apply isMaxOn_iff.mpr <;> intro v _ <;> norm_num <;> linarith [le_abs_self v]

-- Above the threshold, the upper torque bound is attained even on an asymmetric box.
example : IsMaxOn (fun v : ℝ => v - (1 / 2) * |(-1 : ℝ)| * |v|) (Icc (-3) 2) 2 := by
  apply (isMaxOn_iff_three_scores (S := id) (ψ := 1) (p₀ := 1 / 2) (ω := -1)
    (lo := -3) (hi := 2) (u := 2) (by norm_num) (by norm_num) (by norm_num)
    (concaveOn_id (convex_Icc _ _)) (hasDerivAt_id _)).2
  norm_num

-- With the shifted acceleration cost (u - 1)², the switching signal is not just q.
-- At q = -2 and speed -3 the smooth control payoff is -u²-1, maximized at zero.
example : IsMaxOn (fun v : ℝ => -(v - 1) ^ 2 - 2 * v - |(-3 : ℝ) * v|) (Icc (-2) 2) 0 := by
  apply isMaxOn_iff.mpr
  intro v _
  norm_num
  nlinarith [sq_nonneg v, abs_nonneg v]

-- The sign of the work contribution reverses on a negative-speed arc.
example : -(deriv (fun s : ℝ => hamiltonian 2 (Function.update ![-3] 0 s) ![5] ![0]
    (fun _ _ => 0) (fun _ => 0) ![4]) (-3)) = -13 := by
  have h := velocity_adjoint (p₀ := 2) (dg := 0) (ω := ![-3]) (p := ![5]) (q := ![0])
    (u := ![4]) (dA := fun _ => 0) (A := fun _ _ _ => 0) (g := fun _ _ => 0) 0 (by norm_num)
    (fun _ => hasDerivAt_const _ _) (hasDerivAt_const _ _)
  have hsign := SignType.sign_neg (show (-3 : ℝ) < 0 by norm_num)
  norm_num [hsign] at h
  linarith only [h]
