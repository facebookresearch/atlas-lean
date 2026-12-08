/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Tactic.NormNum.LegendreSymbol
import OpenConjectures.NumberTheory.OeisA180017.Statement

open OpenConjectures.NumberTheory.OeisA180017



example : a 0 = 0 := by decide
example : a 8 = 3 := by decide
example : a 9 = -1 := by decide

example (h : digitSumDifferencesRecur) : ∃ n > 100, a n = -1 := by
  obtain ⟨n, hn, hgt⟩ := (h (-1)).exists_gt 100
  exact ⟨n, hgt, hn⟩
