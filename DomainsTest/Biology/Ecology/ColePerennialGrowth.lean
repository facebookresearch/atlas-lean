/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.ColePerennialGrowth
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the immortal perennial's growth factor
-/

open Domains.Biology.Ecology.ColePerennialGrowth

-- At growth factor two, one offspring per year gives a convergent sum of one.
example : HasSum (fun x : ℕ ↦ (1 : ℝ) * (2 : ℝ)⁻¹ ^ (x + 1)) 1 := by
  convert hasSum_geometric_two' (1 : ℝ) using 1
  ext x
  rw [inv_pow, ← div_eq_mul_inv, pow_succ', div_div]

-- At the same growth factor, two offspring per year give a convergent sum of two, not one.
example : ¬ HasSum (fun x : ℕ ↦ (2 : ℝ) * (2 : ℝ)⁻¹ ^ (x + 1)) 1 := by
  have htwo : HasSum (fun x : ℕ ↦ (2 : ℝ) * (2 : ℝ)⁻¹ ^ (x + 1)) 2 := by
    convert hasSum_geometric_two' (2 : ℝ) using 1
    ext x
    rw [inv_pow, ← div_eq_mul_inv, pow_succ', div_div]
  exact fun h ↦ (by norm_num : (2 : ℝ) ≠ 1) (htwo.unique h)

-- Client: the solution for two offspring per year has growth factor three.
example : HasSum (fun x : ℕ ↦ (2 : ℝ) * (3 : ℝ)⁻¹ ^ (x + 1)) 1 :=
  (perennial_hasSum_iff (by norm_num) (by norm_num)).2 (by norm_num)
