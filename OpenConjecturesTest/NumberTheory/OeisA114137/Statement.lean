/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Tactic.NormNum.LegendreSymbol
import OpenConjectures.NumberTheory.OeisA114137.Statement

open OpenConjectures.NumberTheory.OeisA114137


private theorem firstSemiprime : sInf {s : ℕ | s > 1 ∧ s.IsSemiprime ∧ Odd s} = 9 := by
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨by decide, (by decide : Nat.Prime 3).mul_isAlmostPrime_two (by decide : Nat.Prime 3), by decide⟩
  · intro m hm
    by_contra! hlt
    have hodd : Odd m := hm.2.2
    have hlow : 1 < m := hm.1
    interval_cases m <;> norm_num [Nat.odd_iff] at *
    all_goals
      norm_num [Nat.IsSemiprime, Nat.IsAlmostPrime,
        ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 3),
        ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 5),
        ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 7)] at hm
example : a 0 = 8 := by simpa [a] using congrArg (fun m : ℕ => m - 1) firstSemiprime
example (h : unitGapsInfinite) : ∃ n > 100, a n = 1 := by
  obtain ⟨n, hn, hgt⟩ := h.exists_gt 100
  exact ⟨n, hgt, hn⟩
