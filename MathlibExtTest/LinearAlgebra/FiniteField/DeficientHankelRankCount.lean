/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.DeficientHankelRankCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

namespace Matrix.HankelDeficientTests

private abbrev K := ZMod 2
private abbrev H (n : ℕ) (A : Matrix (Fin n) (Fin n) K) := ∃ s : ℕ → K, A = hankelFin n s

-- The rank-one count is unchanged when the size grows from two to four.
example : Nat.card {A // H 2 A ∧ A.rank = 1} = 3 ∧ Nat.card {A // H 4 A ∧ A.rank = 1} = 3 := by
  have h (n : ℕ) (hn : 1 < n) : Nat.card {A // H n A ∧ A.rank = 1} = 3 := by
    have e := (natCard_deficient_hankel_rank (K := K) hn).2 (by decide)
    rw [Nat.card_eq_fintype_card (α := K), ZMod.card] at e
    exact e.trans (by decide)
  exact ⟨h 2 (by decide), h 4 (by decide)⟩

-- The largest deficient bound and the zero-rank endpoint.
example : Nat.card {A // H 4 A ∧ A.rank ≤ 3} = 64 ∧ Nat.card {A // H 1 A ∧ A.rank ≤ 0} = 1 := by
  constructor
  · have e := (natCard_deficient_hankel_rank (K := K) (by decide : 3 < 4)).1
    rw [Nat.card_eq_fintype_card (α := K), ZMod.card] at e
    exact e.trans (by decide)
  · simpa only [Nat.mul_zero, pow_zero] using
      (natCard_deficient_hankel_rank (K := K) (by decide : 0 < 1)).1

-- A trailing nonzero moment can raise rank even when every leading block is singular.
example : (hankelFin 3 (fun t => if t = 4 then (1 : K) else 0)).rank = 1 := by
  let w (i : Fin 3) : K := if i = 2 then 1 else 0
  have he : hankelFin 3 (fun t => if t = 4 then (1 : K) else 0) = diagonal w := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [he, rank_diagonal]; decide

end Matrix.HankelDeficientTests
