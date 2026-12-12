/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SingleBindingEquilibrium
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for the closed-form complex concentration of a single binding equilibrium

The instance `A_T = 3`, `B_T = 5`, `K = 2` exercises the equilibrium relation, the quadratic
equation, the bounds, the closed-form evaluation, and uniqueness, including the fact that the
larger quadratic root lies outside `[0, min A_T B_T]`.

Source: W. Halter, R. M. Murray and F. Allgöwer, "Analysis of primitive genetic interactions
for the design of a genetic signal differentiator", Synthetic Biology (2019), Section 3.2,
Equations (8)-(13) and Proposition 1, https://doi.org/10.1093/synbio/ysz015, PMCID PMC7445770.
-/

namespace DomainsTest.Biology.SingleBindingEquilibrium

open WantedExt.Biology.SingleBindingEquilibriumWanted

private theorem concrete_value :
    complexConc 3 5 2 = (10 - Real.sqrt 40) / 2 := by
  unfold complexConc
  norm_num

private theorem concrete_facts :
    (3 - complexConc 3 5 2) * (5 - complexConc 3 5 2)
      = 2 * complexConc 3 5 2 ∧
    (complexConc 3 5 2)^2 - 10 * complexConc 3 5 2 + 15 = 0 ∧
    0 ≤ complexConc 3 5 2 ∧
    complexConc 3 5 2 ≤ 3 := by
  obtain ⟨heq, hquad, hnn, hle, -⟩ :=
    existsUnique_complex 1 2 2 3 5 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hmin35 : min (3:ℝ) 5 = 3 := min_eq_left (by norm_num)
  have hquad' : (complexConc 3 5 2)^2 - 10 * complexConc 3 5 2 + 15 = 0 := by
    linear_combination hquad
  have hle' : complexConc 3 5 2 ≤ 3 := by
    rw [hmin35] at hle
    exact hle
  exact ⟨heq, hquad', hnn, hle'⟩

private theorem concrete_unique (C : ℝ) (h0 : 0 ≤ C) (hle : C ≤ 3)
    (hC : C ^ 2 - 10 * C + 15 = 0) : C = complexConc 3 5 2 := by
  obtain ⟨-, -, -, -, huniq⟩ :=
    existsUnique_complex 1 2 2 3 5 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hmin35 : min (3:ℝ) 5 = 3 := min_eq_left (by norm_num)
  have hC' : C^2 - (3 + 5 + 2) * C + 3 * 5 = 0 := by linear_combination hC
  have hle' : C ≤ min (3:ℝ) 5 := by
    rw [hmin35]
    exact hle
  exact huniq C h0 hle' hC'

private theorem concrete_other_root_is_root :
    ((10 + Real.sqrt 40) / 2)^2 - 10 * ((10 + Real.sqrt 40) / 2) + 15 = 0 := by
  have hsq : (Real.sqrt 40)^2 = 40 := Real.sq_sqrt (by norm_num)
  linear_combination hsq / 4

private theorem concrete_other_root_outside :
    min (3:ℝ) 5 < (10 + Real.sqrt 40) / 2 := by
  have hmin35 : min (3:ℝ) 5 = 3 := min_eq_left (by norm_num)
  rw [hmin35]
  have hsqrt : (0:ℝ) ≤ Real.sqrt 40 := Real.sqrt_nonneg _
  linarith

end DomainsTest.Biology.SingleBindingEquilibrium
