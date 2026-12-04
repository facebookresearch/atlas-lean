/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.CoalitionalGames.ValueQueryLowerBound
import Mathlib.Tactic.NormNum

/-! Clients of the value-query lower bound on three players. -/

open Finset
open Cslib.Algorithms.Lean.CoalitionalGames
open Cslib.Algorithms.Lean.CoalitionalGames.QueryTree
open MathlibExt.GameTheory.ShapleyValue

namespace Cslib.Algorithms.Lean.CoalitionalGames.ValueQueryLowerBoundTests

#check @QueryTree
#check @mem_queries_of_computes
#check @card_le_length_queries_of_computes
#check @exists_computes_length_queries

/-- Any exact algorithm for `φ₀` on three players asks at least `2 ^ 3 - 1 = 7` queries on the
zero game. -/
example (t : QueryTree (Fin 3) ℝ) (ht : ∀ v, t.run v = shapleyFormula v 0) :
    7 ≤ (t.queries 0).length := by
  simpa using card_le_length_queries_of_computes 0 t ht 0

/-- The same on a game with signed worths: it must ask for the grand coalition, and for the
coalition `{1, 2}` that does not contain the player. -/
example (t : QueryTree (Fin 3) ℝ) (ht : ∀ v, t.run v = shapleyFormula v 0)
    (v : CoopGame (Fin 3)) : univ ∈ t.queries v ∧ ({1, 2} : Finset (Fin 3)) ∈ t.queries v :=
  ⟨mem_queries_of_computes 0 t ht v _ univ_nonempty,
    mem_queries_of_computes 0 t ht v _ (insert_nonempty 1 {2})⟩

/-- The table reader uses exactly seven queries. -/
example (v : CoopGame (Fin 3)) : ((tableReader (0 : Fin 3)).queries v).length = 7 := by
  simpa using length_queries_tableReader (0 : Fin 3) v

/-- A tree that asks nothing is wrong: on the game worth `1` on `{0}` only, `φ₀ = w(3, 1) = 1/3`,
not the constant answer `0`. -/
example : ¬ ∀ v : CoopGame (Fin 3), (done 0 : QueryTree (Fin 3) ℝ).run v = shapleyFormula v 0 := by
  intro h
  have := h (indicatorGame {0} (singleton_nonempty 0))
  rw [shapleyFormula_indicatorGame] at this
  simp [shapleyWeight, Nat.factorial, run] at this
  norm_num at this

/-- The coefficient of `v({1, 2})` in `φ₀` on three players is `-w(3, 3) = -1/3`. -/
example : shapleyFormula (indicatorGame ({1, 2} : Finset (Fin 3)) (insert_nonempty 1 {2})) 0 =
    -1 / 3 := by
  rw [shapleyFormula_indicatorGame, ite_eq_right (by decide)]
  simp [shapleyWeight, Nat.factorial]
  norm_num

/-- One-player boundary: any exact tree asks for `{0}` (`2 ^ 1 - 1 = 1` query), and `tableReader`
makes exactly `1` query. -/
example (t : QueryTree (Fin 1) ℝ) (ht : ∀ v, t.run v = shapleyFormula v 0) (v : CoopGame (Fin 1)) :
    1 ≤ (t.queries v).length ∧ ((tableReader (0 : Fin 1)).queries v).length = 1 :=
  ⟨by simpa using card_le_length_queries_of_computes 0 t ht v,
    by simpa using length_queries_tableReader (0 : Fin 1) v⟩

/-- Negative control on two players: a tree that asks only `{0}` and returns `v({0})` fails to
compute `φ₀` on every game (since `v({1})` is unasked). -/
example : ¬ ∀ v : CoopGame (Fin 2),
    (query ({0} : Finset (Fin 2)) done).run v = shapleyFormula v 0 := by
  intro h
  have := card_le_length_queries_of_computes (0 : Fin 2) (query ({0} : Finset (Fin 2)) done) h 0
  simp [queries] at this

end Cslib.Algorithms.Lean.CoalitionalGames.ValueQueryLowerBoundTests
