/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiniteTiltBinomialTest
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Polynomial

example (P : ℝ[X]) (deg : P.natDegree=2) (p0 : P.eval 0=1) (p1 : P.derivative.eval 0=2)
    (pos : ∀ x>0,0<P.eval x) (dp : ∀ x>0,0<P.derivative.eval x)
    (eq : ∀ x∈({1,2,3}:Finset ℝ),let m := x*P.derivative.eval x/P.eval x
      x^2*P.derivative.derivative.eval x/P.eval x+m-m^2=m*(1-m/2)) : P.eval 4=25 := by
  have f := (finite_tilt_binomial_test 2 (by decide) P deg (by rw [p0]; norm_num)
    (by rw [p1]; norm_num) pos dp {1,2,3} (by
      intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> norm_num)
    (by norm_num)).mp (by simpa only [Nat.cast_ofNat] using eq)
  have v := congrArg (Polynomial.eval 4) f; norm_num [p0,p1] at v; exact v
