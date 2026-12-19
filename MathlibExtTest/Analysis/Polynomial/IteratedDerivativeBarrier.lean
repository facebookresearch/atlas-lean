/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.IteratedDerivativeBarrier
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace IteratedDerivativeBarrierTest
open Polynomial

-- Repeated roots and nonmonic leading coefficient: for 2X²(X−3) at 4 the step is 2/3.
-- The second-derivative bound 8/3 is strictly below the original largest root 3.
example : let p : ℝ[X] := C 2 * (X ^ 2 * (X - C 3))
    p.eval 4 / p.derivative.eval 4 = 2 / 3 ∧
      (∀ r ∈ (derivative^[2] p).roots, r < 8 / 3) ∧ (1 : ℝ) ∈ (derivative^[2] p).roots := by
  let p : ℝ[X] := C 2 * (X ^ 2 * (X - C 3))
  have sp : p.Splits := ((Splits.X_pow 2).mul (Splits.X_sub_C _)).C_mul 2
  have d : p.natDegree = 3 := by
    simp [p, natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0), natDegree_mul, X_sub_C_ne_zero]
  have v : p.eval 4 / p.derivative.eval 4 = 2 / 3 := by norm_num [p, derivative_mul, derivative_pow]
  have bound := iterated_derivative_root_barrier p sp 2 (by decide) (by omega) 4 (by
    intro r hr; simp [p, roots_mul, X_sub_C_ne_zero, two_nsmul,
      Multiset.singleton_add] at hr; rcases hr with rfl | rfl <;> norm_num)
  refine ⟨v, ?_, ?_⟩
  · intro r hr; have h := bound.2 r hr; rw [v] at h; linarith
  · have e : (derivative^[2] p) = C 12 * (X - C 1) := by
      apply Polynomial.funext; intro x
      norm_num [p, Function.iterate_succ_apply', derivative_mul, derivative_pow]; ring
    rw [e, roots_C_mul _ (by norm_num), roots_X_sub_C]; simp

-- A negative scalar factor does not change the barrier or the repeated derivative root.
example : let p : ℝ[X] := C (-3) * (X - C 2) ^ 4
    ∀ r ∈ (derivative^[3] p).roots, r < 3 := by
  let p : ℝ[X] := C (-3) * (X - C 2) ^ 4
  have d : p.natDegree = 4 := by
    rw [show p = _ from rfl, natDegree_C_mul (by norm_num : (-3 : ℝ) ≠ 0)]; simp
  have sp : p.Splits := ((Splits.X_sub_C _).pow 4).C_mul _
  have h := iterated_derivative_root_barrier p sp 3 (by decide) (by omega) 6 (by
    intro r hr; norm_num [p, roots_C_mul, roots_pow, roots_X_sub_C] at hr; linarith)
  change ∀ r ∈ (derivative^[3] p).roots, r < 3
  intro r hr; have e := h.2 r hr; norm_num [p, derivative_mul, derivative_pow] at e; exact e

end IteratedDerivativeBarrierTest
