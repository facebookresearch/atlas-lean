/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.MahlerDerivative
import Mathlib.Tactic.NormNum

namespace MahlerDerivativeTest
open Polynomial

-- All degrees, all phases, and boundary roots: d is the best possible multiplier.
example (a : ℂ) (ha : ‖a‖ ≤ 1) (d : ℕ) (hd : 0 < d) :
    ((X - C a) ^ d).derivative.mahlerMeasure = (d : ℝ) := by
  let p := (X - C a) ^ d
  have deg : p.natDegree = d := by simp [p, natDegree_pow]
  have eq := mahlerMeasure_derivative_eq_of_roots_in_unitDisk p (by omega) (by
    intro w hw; rw [show p.roots = d • ({a} : Multiset ℂ) by simp [p, roots_pow]] at hw
    have wa : w = a := by simpa [hd.ne'] using hw
    simpa [wa] using ha)
  have measure (k : ℕ) : ((X - C a)^k).mahlerMeasure = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mahlerMeasure_mul, ih, mahlerMeasure_X_sub_C, max_eq_left ha, mul_one]
  simpa [p, measure d, deg] using eq

-- The inequality can be strict for a nonconstant derivative: a repeated exterior root
-- at 4 gives M(p′)=8 while dM(p)=32.
example : let p := ((X - C 4) ^ 2 : ℂ[X]);
    p.derivative.mahlerMeasure = 8 ∧ p.natDegree * p.mahlerMeasure = 32 := by
  let p := ((X - C 4) ^ 2 : ℂ[X])
  have der : p.derivative = C 2 * (X - C 4) := by simp [p, derivative_pow]
  change p.derivative.mahlerMeasure = 8 ∧ (p.natDegree : ℝ) * p.mahlerMeasure = 32
  rw [der]; norm_num [p, pow_two, mahlerMeasure_mul, natDegree_mul (X_sub_C_ne_zero _)
    (X_sub_C_ne_zero _)]

end MahlerDerivativeTest
