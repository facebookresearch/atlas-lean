/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.MutuallyAnnihilatingRankPairs
import Mathlib.Algebra.Field.ZMod

namespace Matrix

private abbrev PairFiber (p n a b : ℕ) [Fact p.Prime] :=
  {x : Matrix (Fin n) (Fin n) (ZMod p) × Matrix (Fin n) (Fin n) (ZMod p) //
    x.1 * x.2 = 0 ∧ x.2 * x.1 = 0 ∧ x.1.rank = a ∧ x.2.rank = b}

private theorem spec_count (p n a b : ℕ) [Fact p.Prime] :
    let R (d r : ℕ) := MathlibExt.gaussBinom p d r * ∏ i ∈ Finset.range r, (p ^ d - p ^ i)
    Nat.card (PairFiber p n a b) = if a + b ≤ n then R n a * R (n - a) b else 0 := by
  have h := natCard_mutually_annihilating_rank_pairs (ZMod p) n a b
  dsimp only at h
  rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at h
  exact h

example : Nat.card (PairFiber 2 2 1 1) = 9 := by rw [spec_count]; decide
example : Nat.card (PairFiber 3 2 1 1) = 64 := by rw [spec_count]; decide
example : Nat.card (PairFiber 2 2 0 2) = 6 := by rw [spec_count]; decide
example : Nat.card (PairFiber 2 2 2 1) = 0 := by rw [spec_count]; decide
example : Nat.card (PairFiber 3 0 0 0) = 1 := by rw [spec_count]; decide

-- Direct kernel count on the 256 ordered pairs of two-by-two binary matrices. Checking only
-- the first product gives more pairs, even with both ranks fixed at one.
private abbrev Bits := Fin 4 → ZMod 2

private abbrev rankOne (a : Bits) : Prop := a ≠ 0 ∧ a 0 * a 3 = a 1 * a 2

private abbrev zeroProd (a b : Bits) : Prop :=
  a 0 * b 0 + a 1 * b 2 = 0 ∧ a 0 * b 1 + a 1 * b 3 = 0 ∧
    a 2 * b 0 + a 3 * b 2 = 0 ∧ a 2 * b 1 + a 3 * b 3 = 0

example : (Finset.univ.filter fun x : Bits × Bits =>
    rankOne x.1 ∧ rankOne x.2 ∧ zeroProd x.1 x.2 ∧ zeroProd x.2 x.1).card = 9 := by decide

example : (Finset.univ.filter fun x : Bits × Bits =>
    rankOne x.1 ∧ rankOne x.2 ∧ zeroProd x.1 x.2).card = 27 := by decide

end Matrix
