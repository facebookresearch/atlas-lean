/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Tactic.NormNum.LegendreSymbol
import OpenConjectures.NumberTheory.OeisA119563.Statement

open OpenConjectures.NumberTheory.OeisA119563



example : a 0 = 2 := by decide
example : a 3 = 263 := by decide

example (h : fermatMersennePrimesInfinite) : ∃ n > 100, (a n).Prime := by
  obtain ⟨n, hn, hgt⟩ := h.exists_gt 100
  exact ⟨n, hgt, hn⟩
