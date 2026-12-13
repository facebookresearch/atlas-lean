/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.TriangularSquareZeroRank
import Mathlib.Algebra.Field.ZMod

namespace Matrix

private noncomputable abbrev count (K : Type*) [Field K] (n r : ℕ) :=
  Nat.card {A : Matrix (Fin n) (Fin n) K //
    (∀ i j, j ≤ i → A i j = 0) ∧ A ^ 2 = 0 ∧ A.rank = r}

private def table (q : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 => q ^ (r + 1) * table q n (r + 1) + (q ^ (n - r) - q ^ r) * table q n r

private theorem count_eq_table (K : Type*) [Field K] [Finite K] (n r : ℕ) :
    count K n r = table (Nat.card K) n r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => exact (natCard_strictUpper_squareZero_rank_recurrence K 0 0).1
    | succ r => exact (natCard_strictUpper_squareZero_rank_recurrence K 0 r).2.1
  | succ n ih =>
    cases r with
    | zero => exact (natCard_strictUpper_squareZero_rank_recurrence K (n + 1) 0).1
    | succ r =>
      have h := (natCard_strictUpper_squareZero_rank_recurrence K n r).2.2
      change count K (n + 1) (r + 1) = _ at h
      simpa only [table, ← ih] using h

-- Over the binary field, dimension four splits as 1, 17, 10 and no matrices of larger rank.
example : count (ZMod 2) 4 0 = 1 ∧ count (ZMod 2) 4 1 = 17 ∧
    count (ZMod 2) 4 2 = 10 ∧ count (ZMod 2) 4 3 = 0 := by
  simp only [count_eq_table, Nat.card_eq_fintype_card, ZMod.card]
  decide

-- A strictly upper-triangular 3×3 matrix is square-zero iff its two superdiagonal entries
-- have zero product. These are 1 zero and 5 nonzero matrices over the binary field.
example : (Finset.univ.filter fun v : Fin 3 → ZMod 2 => v 0 * v 2 = 0).card = 6 := by decide

end Matrix
