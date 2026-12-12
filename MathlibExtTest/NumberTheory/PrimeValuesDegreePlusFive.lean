/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeValuesDegreePlusFive
import Mathlib.Tactic

open Polynomial

-- Euler's quadratic takes seven positive prime values at 0 through 6.
example : Irreducible (X ^ 2 + X + 41 : ℤ[X]) := by
  apply irreducible_of_degree_add_five_prime_values _ (Finset.Icc 0 6)
  · have h : (X ^ 2 + X + 41 : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [h]; decide
  · intro x hx; obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hx
    interval_cases x <;> norm_num [Int.prime_iff_natAbs_prime]
