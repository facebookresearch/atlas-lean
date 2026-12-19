/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.ChebyshevHermiteFejer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ChebyshevHermiteFejerTest
open Polynomial Polynomial.Chebyshev Real

-- At one node, the zero-slope interpolant is the constant f(0).
example (f : ℝ → ℝ) : hermiteFejer 1 f = Polynomial.C (f 0) := by
  symm; apply (eq_hermiteFejer_iff 1 (by decide) f _).2
  constructor
  · simp
  · intro k hk; have e : k = 0 := by omega
    subst k; norm_num [Real.cos_pi_div_two]

-- For the identity function the two-node interpolant is not the ordinary value-only interpolant X.
example : hermiteFejer 2 id = Polynomial.C (3 / 2) * X - X ^ 3 := by
  symm; apply (eq_hermiteFejer_iff 2 (by decide) id _).2
  constructor
  · apply lt_of_le_of_lt (natDegree_sub_le ..); apply max_lt <;> norm_num [natDegree_C_mul]
  · intro k hk; let r := cos ((2 * k + 1) * π / (2 * 2))
    have root : (T ℝ 2).eval r = 0 := by
      apply isRoot_of_mem_roots; rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by decide, roots_T_real]
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, by dsimp [r]⟩
    have t : 2 * r ^ 2 = 1 := by norm_num [T_two] at root; nlinarith only [root]
    change _ = r ∧ _; norm_num [derivative_mul, derivative_pow]
    norm_num [r] at t ⊢
    constructor
    · linear_combination -(cos ((2 * (k : ℝ) + 1) * π / 4) / 2) * t
    · linarith only [t]

-- Absolute value is not differentiable at the origin; continuity alone is enough.
example : TendstoUniformlyOn (fun n x ↦ (hermiteFejer n (|·|)).eval x)
    (|·|) Filter.atTop (Set.Icc (-1 : ℝ) 1) :=
  tendstoUniformlyOn_hermiteFejer continuous_abs.continuousOn

-- The second moment is nonzero at an endpoint, where T_n(1)=1.
example (n : ℕ) (hn : 0 < n) : (hermiteFejer n (fun t ↦ (1 - t) ^ 2)).eval 1 = 1 / n := by
  simpa using hermiteFejer_secondMoment n hn 1

end ChebyshevHermiteFejerTest
