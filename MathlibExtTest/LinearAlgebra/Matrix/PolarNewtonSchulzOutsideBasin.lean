/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.PolarNewtonSchulzOutsideBasin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests of the scalar Newton–Schulz examples outside the positive convergence interval -/

open Filter Function Matrix
open scoped Topology

-- The first example stays at one from the second iterate onward.
example : ∃ x : ℝ, Real.sqrt 3 < x ∧ x ^ 3 - 3 * x - 4 = 0 ∧
    polarNewtonSchulzScalar x = -2 ∧ ∀ k : ℕ, (polarNewtonSchulzScalar^[k + 2]) x = 1 := by
  obtain ⟨x, hx, hroot, hfirst, hsecond⟩ := polarNewtonSchulzScalar_outside_basin.1
  refine ⟨x, hx, hroot, hfirst, fun k => ?_⟩
  induction k with
  | zero => exact hsecond
  | succ k ih =>
    rw [show k.succ + 2 = (k + 2).succ by rfl, iterate_succ_apply', ih,
      polarNewtonSchulzScalar_one]

-- The rational example starts above the threshold, crosses zero and tends to minus one.
example : Real.sqrt 3 < (9 / 5 : ℝ) ∧ polarNewtonSchulzScalar (9 / 5) = -(27 / 125 : ℝ) ∧
    Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) (9 / 5)) atTop (𝓝 (-1 : ℝ)) := by
  exact ⟨(Real.sqrt_lt' (by norm_num)).2 (by norm_num),
    by norm_num [polarNewtonSchulzScalar], polarNewtonSchulzScalar_outside_basin.2⟩

-- At the threshold itself, the first and every later iterate is zero.
example (k : ℕ) : (polarNewtonSchulzScalar^[k + 1]) (Real.sqrt 3) = 0 := by
  induction k with
  | zero =>
    rw [Nat.zero_add, iterate_one, polarNewtonSchulzScalar, pow_succ,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  | succ k ih =>
    rw [show k.succ + 1 = (k + 1).succ by rfl, iterate_succ_apply', ih,
      polarNewtonSchulzScalar_zero]
