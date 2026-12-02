/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.LegendreSymbol
import OpenConjectures.NumberTheory.OeisA102847.Statement

open OpenConjectures.NumberTheory.OeisA102847




example : a 0 = 1 := by decide
example : a 4 = 15131 := by decide
example : ¬ Nat.Prime (a 5) := by norm_num [a]

example (h : primeAfterFourth) : ∃ n, 4 < n ∧ 15131 < a n ∧ (a n).Prime := by
  obtain ⟨n, hn, hp⟩ := h
  refine ⟨n, hn, ?_, hp⟩
  have hg : ∀ j : ℕ, a j < a (j+1) := by
    intro j
    simp only [a]
    have : 0 < a j := by
      induction j with
      | zero => decide
      | succ j ih => simp only [a]; positivity
    nlinarith [sq_nonneg (a j - 1 : ℤ)]
  have hs := strictMono_nat_of_lt_succ hg
  simpa [a] using hs hn
