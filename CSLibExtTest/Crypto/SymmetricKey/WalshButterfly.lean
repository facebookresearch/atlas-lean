/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.WalshButterfly
import Mathlib.Tactic.FinCases

/-! Tests for the sign, coordinate order and normalization of the integer butterflies. -/

namespace Cslib.Crypto.SymmetricKey.PilingUp.Tests

-- Unequal middle entries distinguish the natural order from bit reversal; negatives
-- distinguish a signed transform from its absolute spectrum. The block starts at index 1.
private def sample : ℕ → ℤ
  | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | _ => 0

example : (blockCoefficient sample 2 1 0, blockCoefficient sample 2 1 1,
    blockCoefficient sample 2 1 2, blockCoefficient sample 2 1 3) = (11, -3, -5, 1) := by decide

-- For the one-bit identity and nonzero mask, the actual returned column is (0,2).
example : let out := (butterflyWalshColumn 1 1 (by decide) (by decide) id (fun _ => true)).val
    out 0 = 0 ∧ out 1 = 2 := by
  dsimp only
  constructor <;> rw [butterflyWalshColumn_eq_sum] <;> decide

private def nonlinear (x : Fin 2 → Bool) (_ : Fin 1) := x 0 && x 1

example :
    let out := (butterflyWalshColumn 2 1 (by decide) (by decide) nonlinear (fun _ => true)).val
    out 0 = 2 ∧ out 1 = 2 ∧ out 2 = 2 ∧ out 3 = -2 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [butterflyWalshColumn_eq_sum] <;> decide

-- A zero component mask is allowed: it yields a DC spike, not an all-zero spectrum.
example :
    let out := (butterflyWalshColumn 2 1 (by decide) (by decide) nonlinear (fun _ => false)).val
    ∀ u, out u = if u.val = 0 then 4 else 0 := by
  intro out u; dsimp only [out]; rw [butterflyWalshColumn_eq_sum]
  fin_cases u <;> decide

example (s : (Fin 3 → Bool) → (Fin 2 → Bool)) (v : Fin 2 → Bool) :
    (∑ u : Fin 8, ((butterflyWalshColumn 3 2 (by decide) (by decide) s v).val u) ^ 2) = 64 := by
  exact butterflyWalshColumn_energy 3 2 (by decide) (by decide) s v

end Cslib.Crypto.SymmetricKey.PilingUp.Tests
