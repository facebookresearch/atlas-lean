/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import OpenConjectures.Combinatorics.OddLatinSquareTransversal.Statement
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Basic

/-! External source interfaces and concrete boundary checks. -/

namespace OpenConjecturesTest.OddLatinSquareTransversal

open OpenConjectures.Combinatorics.OddLatinSquareTransversal

/-- Finite row and column injections give exactly one occurrence of every symbol. -/
theorem source_rows_columns {n : ℕ} (L : LatinSquare n) :
    (∀ i, Function.Bijective (L.mat i)) ∧
      (∀ j, Function.Bijective (fun i => L.mat i j)) := by
  constructor
  · intro i
    exact (Finite.injective_iff_bijective).mp (L.row_injective i)
  · intro j
    exact (Finite.injective_iff_bijective).mp (L.col_injective j)

/-- One cell per row, bijective columns and bijective symbols is a full transversal. -/
theorem source_transversal {n : ℕ} (L : LatinSquare n) (s : Fin n → Fin n) :
    IsTransversal L s ↔
      Function.Bijective s ∧ Function.Bijective (fun i => L.mat i (s i)) := by
  simp only [IsTransversal, Finite.injective_iff_bijective]

private def orderThree : LatinSquare 3 where
  mat i j := i + j
  row_injective := by decide
  col_injective := by decide

/-- The diagonal of the cyclic order-three square has all rows, columns and symbols. -/
theorem order_three_transversal : IsTransversal orderThree id := by
  unfold IsTransversal
  decide
example : orderThree.mat 0 0 = 0 ∧ orderThree.mat 1 1 = 2 ∧
    orderThree.mat 2 2 = 1 := by decide
example : ¬ IsTransversal orderThree (fun _ => 0) := by
  unfold IsTransversal
  decide
example : ¬ IsTransversal orderThree (fun i => -i) := by
  unfold IsTransversal
  decide

private def orderTwo : LatinSquare 2 where
  mat i j := i + j
  row_injective := by decide
  col_injective := by decide

/-- The genuine order-two Latin square has no full transversal. -/
theorem order_two_counterexample : ¬ ∃ s, IsTransversal orderTwo s := by
  unfold IsTransversal
  decide

private def orderOne : LatinSquare 1 where
  mat _ _ := 0
  row_injective := by decide
  col_injective := by decide

example : IsTransversal orderOne id := by
  unfold IsTransversal
  decide

/-- The odd-order conjecture uses all rows and bijective column and symbol selections. -/
theorem source_claim : conjecture ↔ ∀ n : ℕ, Odd n → ∀ L : LatinSquare n,
    ∃ s : Fin n → Fin n,
      Function.Bijective s ∧ Function.Bijective (fun i => L.mat i (s i)) := by
  constructor
  · intro h n hn L
    obtain ⟨s, hs⟩ := h n hn L
    exact ⟨s, (source_transversal L s).mp hs⟩
  · intro h n hn L
    obtain ⟨s, hs⟩ := h n hn L
    exact ⟨s, (source_transversal L s).mpr hs⟩

end OpenConjecturesTest.OddLatinSquareTransversal
