/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedHofstadterSingleAntecedent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Classical MetaMathlibExt

-- At order one every positive fibre has two elements, so only zero contributes.
example (n : ℕ) (hn : 0 < n) :
    ((Finset.range n).filter fun j => Nat.card {m // hofstadterF 1 m = j} = 1).card = 1 := by
  have h := hofstadter_single_antecedent_count (k := 1) le_rfl
    (α := 1 / 2) (β := 2) (by norm_num) (by norm_num)
  have he := (h.1 n hn).2
  simp only [Nat.sub_self, Function.iterate_zero_apply] at he
  omega

-- The singleton fibre over 7 is excluded at cutoff 7 and included at cutoff 8.
example :
    ((Finset.range 7).filter fun j => Nat.card {m // hofstadterF 2 m = j} = 1).card = 3 ∧
    ((Finset.range 8).filter fun j => Nat.card {m // hofstadterF 2 m = j} = 1).card = 4 := by
  have hsq : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnonneg := Real.sqrt_nonneg (5 : ℝ)
  have hone : 1 < Real.sqrt (5 : ℝ) := by
    by_contra! ht
    have hle := (sq_le_sq₀ hnonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr ht
    norm_num [hsq] at hle
  have ha : 0 < (Real.sqrt 5 - 1) / 2 ∧ ((Real.sqrt 5 - 1) / 2) ^ 2 +
      (Real.sqrt 5 - 1) / 2 - 1 = 0 := by
    constructor
    · linarith only [hone]
    · nlinarith only [hsq]
  have hb : 0 < (Real.sqrt 5 + 1) / 2 ∧ ((Real.sqrt 5 + 1) / 2) ^ 2 -
      ((Real.sqrt 5 + 1) / 2) ^ (2 - 1 : ℕ) - 1 = 0 := by
    constructor
    · positivity
    · rw [show (2 : ℕ) - 1 = 1 by decide, pow_one]
      nlinarith only [hsq]
  have h := hofstadter_single_antecedent_count (k := 2) le_rfl ha hb
  constructor
  · rw [(h.1 7 (by decide)).1] <;> decide
  · rw [(h.1 8 (by decide)).1] <;> decide
