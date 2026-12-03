/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.Analysis.SpecialFunctions.Gamma.IterateRpow

open MetaMathlibExt Real

-- At the minimum base and first admissible index, both steps are ordinary exponentials.
example : exp (exp (exp 1)) < Gamma (exp (exp 1)) := by
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, exp_one_rpow] using
    iterate_rpow_succ_lt_Gamma_iterate_rpow (hb := le_rfl) (hn := Nat.one_pos)

-- At index two, Gamma is applied to the second iterate from the base.
example : (3 : ℝ) ^ ((3 : ℝ) ^ (27 : ℝ)) < Gamma ((3 : ℝ) ^ (27 : ℝ)) := by
  have hfirst : (3 : ℝ) ^ (3 : ℝ) = 27 := by norm_num [rpow_ofNat]
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, hfirst] using
    iterate_rpow_succ_lt_Gamma_iterate_rpow (hb := exp_one_lt_three.le)
      (hn := show 0 < 2 by decide)

-- Height zero on the right: the top term is the value of the first tower.
example : (2 : ℝ) ∈ Set.Ioc 1 3 ∧
    (fun x : ℝ => (2 : ℝ) ^ x)^[1] 1 = (fun x : ℝ => (3 : ℝ) ^ x)^[0] 2 := by
  constructor
  · norm_num [Set.mem_Ioc]
  · have hleft : (fun x : ℝ => (2 : ℝ) ^ x)^[1] 1 = 2 := by simp
    have hright : (fun x : ℝ => (3 : ℝ) ^ x)^[0] 2 = 2 := by simp
    rw [hleft, hright]

-- At the closed upper endpoint, both sides compute to 4.
example : (2 : ℝ) ∈ Set.Ioc 1 2 ∧
    (fun x : ℝ => (2 : ℝ) ^ x)^[2] 1 = (fun x : ℝ => (2 : ℝ) ^ x)^[1] 2 := by
  constructor
  · norm_num [Set.mem_Ioc]
  · have hleft : (fun x : ℝ => (2 : ℝ) ^ x)^[2] 1 = 4 := by
      norm_num [Function.iterate_succ_apply', rpow_ofNat]
    have hright : (fun x : ℝ => (2 : ℝ) ^ x)^[1] 2 = 4 := by
      norm_num [Function.iterate_succ_apply', rpow_ofNat]
    rw [hleft, hright]

-- At positive height with an interior top term, both sides compute to 16.
example : (2 : ℝ) ∈ Set.Ioc 1 4 ∧
    (fun x : ℝ => (2 : ℝ) ^ x)^[3] 1 = (fun x : ℝ => (4 : ℝ) ^ x)^[1] 2 := by
  constructor
  · norm_num [Set.mem_Ioc]
  · have hleft : (fun x : ℝ => (2 : ℝ) ^ x)^[3] 1 = 16 := by
      norm_num [Function.iterate_succ_apply', rpow_ofNat]
    have hright : (fun x : ℝ => (4 : ℝ) ^ x)^[1] 2 = 16 := by
      norm_num [Function.iterate_succ_apply', rpow_ofNat]
    rw [hleft, hright]

-- Client check at a positive height with equal bases, which are allowed.
example : ∃ p : ℕ, ∃ c ∈ Set.Ioc 1 (3 : ℝ),
    (fun x : ℝ => (3 : ℝ) ^ x)^[2] 1 = (fun x : ℝ => (3 : ℝ) ^ x)^[p] c := by
  have h : exp (1 / exp 1) < (3 : ℝ) := calc
    exp (1 / exp 1) < exp 1 := by
      apply exp_lt_exp.mpr
      exact (div_lt_iff₀ (exp_pos 1)).mpr (by simp)
    _ < 3 := exp_one_lt_three
  exact exists_tetration_eq_iterate_rpow h h (by decide)
