/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Tactic.NormNum.LegendreSymbol
import OpenConjectures.NumberTheory.OeisA004290.Statement

open OpenConjectures.NumberTheory.OeisA004290


private theorem one : a 1 = 1 := by
  apply IsLeast.csInf_eq
  exact ⟨by decide, fun m hm => hm.1⟩
private theorem two : a 2 = 10 := by
  apply IsLeast.csInf_eq
  constructor
  · decide
  · intro m hm
    by_contra! hlt
    interval_cases m <;> revert hm <;> decide
example : a 1 = 1 := one
example : a 2 = 10 := two
example (h : binaryDigitMultipleBound) : 10 < a 9 := by
  simpa [two] using h 1 (by decide) 2 (by decide) (by decide)


example : a 0 = 0 := by
  unfold a
  apply Nat.sInf_eq_zero.mpr
  right
  ext m
  constructor
  · rintro ⟨hm, hd, _⟩
    rcases hd with ⟨k, hk⟩
    simp at hk
    exact False.elim ((Nat.ne_of_gt hm) hk)
  · intro hm
    exact False.elim hm
