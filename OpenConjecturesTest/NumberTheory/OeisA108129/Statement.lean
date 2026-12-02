/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Tactic.NormNum.Prime
import OpenConjectures.NumberTheory.OeisA108129.Statement

open OpenConjectures.NumberTheory.OeisA108129


example : a 0 = 0 := by simp [a]
example (h : smallestRieselIndex) : a 1 ≠ -1 := h.2 1 ⟨by decide, by decide⟩
example (h : smallestRieselIndex) : a 254602 = -1 := h.1


example : a 1 = 2 := by
  classical
  have hx : ∃ m : PNat, (1 * 2^(m:ℕ)-1).Prime := ⟨2, by decide⟩
  have hk : PNat.find hx = 2 := by
    apply (PNat.find_eq_iff hx).mpr
    constructor
    · decide
    · intro m hm
      have hmpos := m.pos
      have hmnat : (m : ℕ) = 1 := by change (m:ℕ) < 2 at hm; omega
      norm_num [hmnat]
  simp only [a, show (1 : ℕ) ≠ 0 by decide, ite_false]
  change (if h : ∃ m : PNat, (1 * 2^(m:ℕ)-1).Prime then ((PNat.find h : PNat) : ℤ) else -1) = 2
  rw [dite_eq_left hx, hk]
  rfl
