/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.TriangularHookCount
import Mathlib.Algebra.Field.ZMod

namespace Matrix.TriangularHookTests

private abbrev K := ZMod 2
private noncomputable abbrev T (n k : ℕ) := Nat.card {A : Matrix (Fin n) (Fin n) K //
  (∀ i j, j ≤ i → A i j = 0) ∧ ∀ j : ℕ, (A ^ (j + 1)).rank = n - k - j}

-- In size four the two boundary shapes are (3,1) and (2,1,1), not the two-part shape (2,2).
example : T 4 2 = 28 ∧ T 4 3 = 17 := by
  constructor
  · have h := natCard_strictUpper_hook_jordan K (n := 4) (k := 2) (by decide) (by decide)
    rw [Nat.card_eq_fintype_card (α := K), ZMod.card] at h; exact h.trans (by decide)
  · have h := natCard_strictUpper_hook_jordan K (n := 4) (k := 3) (by decide) (by decide)
    rw [Nat.card_eq_fintype_card (α := K), ZMod.card] at h; exact h.trans (by decide)

-- Interior hook (3,1,1), and the smallest case (2,1) where both endpoint conditions hold.
example : T 5 3 = 248 ∧ T 3 2 = 5 := by
  constructor
  · have h := natCard_strictUpper_hook_jordan K (n := 5) (k := 3) (by decide) (by decide)
    rw [Nat.card_eq_fintype_card (α := K), ZMod.card] at h; exact h.trans (by decide)
  · have h := natCard_strictUpper_hook_jordan K (n := 3) (k := 2) (by decide) (by decide)
    rw [Nat.card_eq_fintype_card (α := K), ZMod.card] at h; exact h.trans (by decide)

end Matrix.TriangularHookTests
