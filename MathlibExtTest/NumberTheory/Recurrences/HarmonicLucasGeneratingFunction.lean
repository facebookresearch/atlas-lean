/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.HarmonicLucasGeneratingFunction
import Mathlib.Tactic.NormNum

open MetaMathlibExt
open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted

-- When the roots are 1 and -1, the logarithms simplify on both sides of zero.
example : ∃ r > 0, ∀ x : ℝ, |x| < r →
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * (lucasU ⟨0, -1, by decide⟩ n : ℝ) * x ^ n)
      (-((Real.log ((1 - x) / (1 + x)) + x * Real.log (1 - x ^ 2)) / (2 * (1 - x ^ 2)))) := by
  let p : LucasSequenceParams := ⟨0, -1, by decide⟩
  obtain ⟨r, hr, hs⟩ := hasSum_harmonic_mul_lucasU p (by decide)
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  have h := hs x hx
  have hsqrt : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hratio : (2 - 2 * x) / (2 + 2 * x) = (1 - x) / (1 + x) := by
    rw [show 2 - 2 * x = 2 * (1 - x) by ring, show 2 + 2 * x = 2 * (1 + x) by ring]
    exact mul_div_mul_left _ _ (by norm_num)
  norm_num [p, ← sub_eq_add_neg, hsqrt, hratio] at h
  exact h

-- The coefficient of x is +1 for every admissible pair, distinguishing the two signs.
example (p : LucasSequenceParams) : (harmonic 1 : ℚ) * (lucasU p 1 : ℚ) = 1 := by
  norm_num [harmonic, lucasU, Finset.sum_range_succ]

-- At the repeated root 1, the Lucas sequence still has a nonzero linear coefficient,
-- but the discriminant in the denominator vanishes, so the theorem excludes this pair.
example : let p : LucasSequenceParams := ⟨2, 1, one_ne_zero⟩
    p.p ^ 2 - 4 * p.q = 0 ∧ lucasU p 1 = 1 := by decide
