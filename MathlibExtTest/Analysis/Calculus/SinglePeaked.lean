/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.SinglePeaked
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for single-peaked functions

* The parabola `x ↦ -(x - 3)²` is single-peaked, with peak `3`, where it is largest.
* A constant function is not single-peaked, so its peak is `0`.
-/

namespace MathlibExtTest.Analysis.Calculus.SinglePeaked

open MathlibExt.Analysis.Calculus.SinglePeaked

private theorem hasDerivAt_parabola (x : ℝ) :
    HasDerivAt (fun y : ℝ => -(y - 3) ^ 2) (-(2 * (x - 3))) x := by
  have h := (((hasDerivAt_id x).sub_const (3 : ℝ)).pow 2).neg
  convert h using 1
  · funext y
    simp
  · simp

private theorem isSinglePeaked_parabola : IsSinglePeaked fun x : ℝ => -(x - 3) ^ 2 := by
  refine ⟨fun x => (hasDerivAt_parabola x).differentiableAt, 3, ?_, ?_, ?_⟩
  · rw [(hasDerivAt_parabola 3).deriv]
    ring
  · intro x hx
    rw [(hasDerivAt_parabola x).deriv]
    linarith
  · intro x hx
    rw [(hasDerivAt_parabola x).deriv]
    linarith

private theorem peak_parabola : peak (fun x : ℝ => -(x - 3) ^ 2) = 3 :=
  peak_eq_of_deriv_eq_zero isSinglePeaked_parabola (by
    rw [(hasDerivAt_parabola 3).deriv]
    ring)

-- The parabola is largest at its peak, and only there.
example : ∀ x : ℝ, -(x - 3) ^ 2 ≤ -((3 : ℝ) - 3) ^ 2 :=
  (eq_peak_iff_forall_le isSinglePeaked_parabola).1 peak_parabola.symm

example : -((2 : ℝ) - 3) ^ 2 < -((3 : ℝ) - 3) ^ 2 := by
  have h := apply_lt_apply_peak isSinglePeaked_parabola (x := 2) (by rw [peak_parabola]; norm_num)
  rwa [peak_parabola] at h

-- A constant function is not single-peaked, so its peak is `0`.
private theorem not_isSinglePeaked_const : ¬ IsSinglePeaked fun _ : ℝ => (1 : ℝ) := by
  rintro ⟨-, v, -, hlt, -⟩
  have h := hlt (v - 1) (by linarith)
  simp at h

example : peak (fun _ : ℝ => (1 : ℝ)) = 0 := by
  rw [peak, dite_eq_right not_isSinglePeaked_const]

end MathlibExtTest.Analysis.Calculus.SinglePeaked
