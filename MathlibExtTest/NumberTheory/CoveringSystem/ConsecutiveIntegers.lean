/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CoveringSystem.ConsecutiveIntegers
import Mathlib.Data.Fintype.Basic

namespace CoveringConsecutiveIntegersTest

open MathlibExt.NumberTheory.CoveringConsecutiveIntegersErdosProblem275Wanted

-- The two residue classes with repeated modulus 2 cover all integers.
example (x : ℤ) : ∃ i : Fin 2, x ≡ (i.val : ℤ) [ZMOD 2] := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩

private def residue (i : Fin 2) : ℤ := if i = 0 then 0 else 1
private def modulus (i : Fin 2) : ℕ := if i = 0 then 2 else 4

-- The classes 0 mod 2 and 1 mod 4 cover -4, -3, -2, but miss -1.
example :
    (∀ x : ℤ, -4 ≤ x → x < -4 + (2 : ℤ) ^ 2 - 1 → ∃ i, x ≡ residue i [ZMOD modulus i]) ∧
      ¬ (∃ i, (-1 : ℤ) ≡ residue i [ZMOD modulus i]) := by
  constructor
  · intro x hx hx'
    have h : x = -4 ∨ x = -3 ∨ x = -2 := by omega
    rcases h with rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  · decide

-- A client can use the exported proof without unfolding the statement.
example : coveringConsecutiveCoversAll := coveringConsecutiveCoversAll_holds

end CoveringConsecutiveIntegersTest
