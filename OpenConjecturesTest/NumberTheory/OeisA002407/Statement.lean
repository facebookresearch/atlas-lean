/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Tactic.NormNum.LegendreSymbol
import OpenConjectures.NumberTheory.OeisA002407.Statement

open OpenConjectures.NumberTheory.OeisA002407



example : IsCubanPrime 7 := by exact ⟨by decide, 1, by decide, by decide⟩
example : ¬ IsCubanPrime 1 := by intro h; exact (by decide : ¬ Nat.Prime 1) h.1

example (h : cubanPrimesInfinite) : ∃ p > 100, p.Prime ∧ ∃ k > 0, p + k^3 = (k+1)^3 := by
  obtain ⟨p, hp, hgt⟩ := h.exists_gt 100
  exact ⟨p, hgt, hp⟩
