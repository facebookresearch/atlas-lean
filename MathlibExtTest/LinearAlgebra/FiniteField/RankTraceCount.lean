/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.RankTraceCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

namespace Matrix

private noncomputable abbrev N (p n r : ℕ) [Fact p.Prime] (t : ZMod p) :=
  Nat.card {A : Matrix (Fin n) (Fin n) (ZMod p) // A.rank = r ∧ A.trace = t}

example : N 3 2 1 1 = N 3 2 1 2 :=
  (natCard_rank_trace (ZMod 3) 2 1).1 1 2 (by decide) (by decide)

-- At rank one over F₂ the zero trace occurs three fewer times; the absolute counts are 3 and 6.
example : (N 2 2 1 0 : ℤ) - N 2 2 1 1 = -3 := by
  have h := (natCard_rank_trace (ZMod 2) 2 1).2.1 1 (by decide)
  rw [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at h
  exact h

example : N 2 2 1 0 = 3 ∧ N 2 2 1 1 = 6 := by
  have h := (natCard_rank_trace (ZMod 2) 2 1).2.2
  have hz := h 0
  have ho := h 1
  rw [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at hz ho
  simp only [ite_true, ite_eq_right (show (1 : ZMod 2) ≠ 0 by decide)] at hz ho
  change 2 * (N 2 2 1 0 : ℤ) = 6 at hz
  change 2 * (N 2 2 1 1 : ℤ) = 12 at ho
  omega

-- Full rank, the empty matrix and an impossible rank.
example : (N 3 2 2 0 : ℤ) - N 3 2 2 1 = 3 := by
  have h := (natCard_rank_trace (ZMod 3) 2 2).2.1 1 (by decide)
  rw [Nat.card_eq_fintype_card (α := ZMod 3), ZMod.card] at h
  exact h
example : (N 2 0 0 0 : ℤ) - N 2 0 0 1 = 1 := by
  have h := (natCard_rank_trace (ZMod 2) 0 0).2.1 1 (by decide)
  rw [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at h
  exact h
example : (N 2 2 3 0 : ℤ) - N 2 2 3 1 = 0 := by
  have h := (natCard_rank_trace (ZMod 2) 2 3).2.1 1 (by decide)
  rw [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at h
  exact h

-- Kernel enumeration using determinant and diagonal sum, independent of the formula.
private abbrev rankOneTrace (t : ZMod 2) (a : Fin 4 → ZMod 2) : Prop :=
  a ≠ 0 ∧ a 0 * a 3 = a 1 * a 2 ∧ a 0 + a 3 = t

example : (Finset.univ.filter (rankOneTrace 0)).card = 3 := by decide
example : (Finset.univ.filter (rankOneTrace 1)).card = 6 := by decide

end Matrix
