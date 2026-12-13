/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SilentBitProtectionSwitch
import Mathlib.Tactic

open InformationTheory Set

-- At budget two both all-or-nothing allocations win, but the seemingly even split loses.
example : let S := fun (i j : ℕ) => ((2:ℝ)^i)^2+5*2^j
    (∀ k l : ℕ,k+l=2 → S k l≤S 2 0) ∧ (∀ k l : ℕ,k+l=2 → S k l≤S 0 2) ∧
      ¬∀ k l : ℕ,k+l=2 → S k l≤S 1 1 := by
  intro S; have law := silent_bit_protection_switch 2 5 (by norm_num) (by norm_num)
  refine ⟨(law 2 0 (by decide)).mpr (Or.inl ⟨rfl,by norm_num⟩),
    (law 0 2 (by decide)).mpr (Or.inr ⟨rfl,by norm_num⟩),?_⟩
  intro win; have bad := (law 1 1 (by decide)).mp win; norm_num at bad
