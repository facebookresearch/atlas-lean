/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeastNonresidueBound

-- At the smallest odd prime the least positive nonsquare is two.
example : IsLeast {n : ℕ | 0 < n ∧ ¬IsSquare (n : ZMod 3)} 2 := by
  obtain ⟨m, hm, _⟩ := Nat.exists_isLeast_nonsquare_lt_sqrt_add_one 3 (by decide)
  have h₂ : 2 ∈ {n : ℕ | 0 < n ∧ ¬IsSquare (n : ZMod 3)} := by decide +kernel
  have hm₂ := hm.2 h₂
  obtain ⟨hp, hs⟩ := hm.1
  have h₁ : m ≠ 1 := by rintro rfl; simp at hs
  simpa [show m = 2 by omega] using hm
