/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.ExtendedLaguerre
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ExtendedLaguerreTest
open Polynomial Finset

-- The ordinary Laguerre inequality alone does not detect the nonreal pair of X³+X.
private noncomputable def p : ℝ[X] := X ^ 3 + X

private lemma first (x : ℝ) : p.extendedLaguerre 1 x = 3 * x ^ 4 + 1 := by
  norm_num [extendedLaguerre, p, sum_range_succ, Function.iterate_succ_apply', derivative_add,
    derivative_pow, derivative_mul, Nat.factorial]; ring

private lemma second : p.extendedLaguerre 2 0 = -2 := by
  norm_num [extendedLaguerre, p, sum_range_succ, Function.iterate_succ_apply', derivative_add,
    derivative_pow, derivative_mul, Nat.factorial]

example : (∀ x : ℝ, 0 ≤ p.extendedLaguerre 1 x) ∧ ¬p.Splits := by
  refine ⟨fun x ↦ by rw [first]; positivity, ?_⟩
  have d : p.natDegree = 3 := by dsimp [p]; compute_degree; norm_num
  intro split
  have pn : p ≠ 0 := ne_zero_of_natDegree_gt (show 0 < p.natDegree by omega)
  have h := (splits_iff_extendedLaguerre p pn).mp split 0 2
    (by decide) (by omega)
  rw [second] at h; norm_num at h

-- At the double root of 2(X−1)², the nonreal displacement y=3 contributes exactly 4·3⁴.
example : let f : ℝ[X] := C 2 * (X - 1) ^ 2
    (∑ n ∈ range (f.natDegree + 1), f.extendedLaguerre n 1 * (3 : ℝ) ^ (2 * n)) = 324 := by
  intro f; rw [← norm_sq_eval_eq_sum_extendedLaguerre]
  norm_num [f, norm_mul, norm_pow]

-- The criterion is vacuous for a nonzero constant.
example (r : ℝ) (hr : r ≠ 0) : (C r).Splits := by
  apply (splits_iff_extendedLaguerre (C r) (C_ne_zero.mpr hr)).mpr
  intro _ n h₁ h₂; simp at h₂; omega

end ExtendedLaguerreTest
