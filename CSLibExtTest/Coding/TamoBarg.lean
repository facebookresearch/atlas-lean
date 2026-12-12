/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.TamoBarg
import Mathlib.Algebra.Field.ZMod

open Cslib.CodingTheory TamoBarg

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- The boundary k = nr/(r+1) is included, with distance two over the seven-element field.
example : ∃ α : Fin 2 × Fin 3 → ZMod 7,
    Module.finrank (ZMod 7) (evalCode 4 α) = 4 ∧ (evalCode 4 α).minDist = 2 := by
  obtain ⟨α, -, hdim, hdist, -⟩ := exists_optimal_lrc (ZMod 7) (n := 6) (k := 4) (r := 2)
    (by decide) (by decide) (by decide) (by simp [ZMod.card]) (by simp [ZMod.card]) (by decide)
  exact ⟨α, hdim, hdist⟩

-- The length and divisibility conditions alone allow k = 5, which would predict distance zero.
example : (2 + 1 : ℕ) ∣ 6 ∧ (2 + 1 : ℕ) ∣ (7 - 1) ∧
    (6 : ℤ) - 5 - ((5 ⌈/⌉ (2 : ℕ) : ℕ) : ℤ) + 2 = 0 := by decide

example (C : LinearCode (ZMod 7) (Fin 6)) : C.minDist ≠ 0 := by
  intro hzero
  have h := LinearCode.one_le_minDist C
  rw [hzero] at h
  norm_num at h
