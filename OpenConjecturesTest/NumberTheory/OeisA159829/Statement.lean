/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Tactic.NormNum.LegendreSymbol
import OpenConjectures.NumberTheory.OeisA159829.Statement

open OpenConjectures.NumberTheory.OeisA159829


example : (1^3 + 1^3 + 1 : ℕ).Prime := by decide
example (h : threePowerPrimesInfinite) : ∃ p > 100, p.Prime ∧ ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ p=n^3+m^3+1 := by
  obtain ⟨p, hp, hgt⟩ := (h 3 (by decide)).exists_gt 100
  obtain ⟨n, m, hn, hm, hprime, heq⟩ := hp
  exact ⟨p, hgt, hprime, n, m, hn, hm, heq⟩
