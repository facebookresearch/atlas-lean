/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ApproximateCore
public import MathlibExt.GameTheory.ShapleyValueFormula
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Shapley value of a two-player game, and a value that is not individually rational

For two players the subset formula pays each player its standalone worth plus half of the
surplus `v(N) − v({0}) − v({1})` (`shapleyFormula_fin_two`). So the Shapley value is individually
rational exactly when that surplus is nonnegative
(`shapleyFormula_individuallyRational_fin_two_iff`).

The game `subadditivePair`, a small example constructed here, has standalone worths `1` and `1`
and grand worth `0`. Its Shapley
value is `(0, 0)`, below each standalone worth, and its core is empty: the singleton weights are
balanced and give the positive gap `1 + 1 > 0`. Efficiency makes the value feasible, not stable.

## References

* Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press (1994),
  Definition 291.2.
* L. S. Shapley, "A Value for n-Person Games", *Contributions to the Theory of Games II*,
  Annals of Mathematics Studies 28, Princeton University Press (1953), 307–317.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ShapleyTwoPlayer

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted
open MathlibExt.GameTheory.ApproximateCore

private theorem coe_pair_eq_univ : (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) = Set.univ := by
  ext x
  fin_cases x <;> simp

private theorem shapleyWeight_two_one : shapleyWeight 2 1 = 1 / 2 := by
  norm_num [shapleyWeight, Nat.factorial]

private theorem shapleyWeight_two_two : shapleyWeight 2 2 = 1 / 2 := by
  norm_num [shapleyWeight, Nat.factorial]

/-- **The Shapley value of a two-player game.** Each player receives its standalone worth plus
half of the surplus `v(N) − v({0}) − v({1})`. -/
theorem shapleyFormula_fin_two (v : CoopGame (Fin 2)) (i : Fin 2) :
    shapleyFormula v i =
      v.charFun {i} + (v.charFun Set.univ - v.charFun {0} - v.charFun {1}) / 2 := by
  rw [shapleyFormula_apply, Fintype.card_fin]
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · have hf : univ.filter (fun S : Finset (Fin 2) => (0 : Fin 2) ∈ S) = {{0}, {0, 1}} := by
      decide
    have he0 : ({0} : Finset (Fin 2)).erase 0 = ∅ := by decide
    have he1 : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := by decide
    have hc : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
    rw [hf, sum_pair (by decide), he0, he1, hc, card_singleton, shapleyWeight_two_one,
      shapleyWeight_two_two, coe_pair_eq_univ]
    simp only [coe_singleton, coe_empty, v.empty]
    ring
  · have hf : univ.filter (fun S : Finset (Fin 2) => (1 : Fin 2) ∈ S) = {{1}, {0, 1}} := by
      decide
    have he0 : ({1} : Finset (Fin 2)).erase 1 = ∅ := by decide
    have he1 : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
    have hc : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
    rw [hf, sum_pair (by decide), he0, he1, hc, card_singleton, shapleyWeight_two_one,
      shapleyWeight_two_two, coe_pair_eq_univ]
    simp only [coe_singleton, coe_empty, v.empty]
    ring

/-- **Individual rationality of the two-player Shapley value.** The Shapley value of a two-player
game pays every player at least its standalone worth exactly when the grand coalition is worth at
least the two standalone worths together. -/
theorem shapleyFormula_individuallyRational_fin_two_iff (v : CoopGame (Fin 2)) :
    (∀ i, v.charFun {i} ≤ shapleyFormula v i) ↔
      v.charFun {0} + v.charFun {1} ≤ v.charFun Set.univ := by
  simp only [shapleyFormula_fin_two]
  constructor
  · intro h
    linarith [h 0]
  · intro h i
    linarith

/-- **Two players with standalone worths `1` and `1` and grand worth `0`.** -/
noncomputable def subadditivePair : CoopGame (Fin 2) where
  charFun S := by
    classical
    exact if S = {0} ∨ S = {1} then 1 else 0
  empty := by
    simp only [Set.empty_ne_singleton, or_self, ite_false]

private theorem subadditivePair_charFun_singleton (i : Fin 2) :
    subadditivePair.charFun {i} = 1 := by
  simp only [subadditivePair]
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl <;> simp

private theorem subadditivePair_charFun_univ : subadditivePair.charFun Set.univ = 0 := by
  have h0 : (Set.univ : Set (Fin 2)) ≠ {0} := fun h => by
    have := h ▸ Set.mem_univ (1 : Fin 2)
    simp at this
  have h1 : (Set.univ : Set (Fin 2)) ≠ {1} := fun h => by
    have := h ▸ Set.mem_univ (0 : Fin 2)
    simp at this
  simp only [subadditivePair, h0, h1, or_self, ite_false]

/-- The Shapley value of `subadditivePair` is `(0, 0)`. -/
theorem shapleyFormula_subadditivePair : shapleyFormula subadditivePair = 0 := by
  funext i
  rw [shapleyFormula_fin_two, subadditivePair_charFun_singleton,
    subadditivePair_charFun_singleton, subadditivePair_charFun_singleton,
    subadditivePair_charFun_univ]
  norm_num

private theorem shapleyFormula_subadditivePair_lt (i : Fin 2) :
    shapleyFormula subadditivePair i < subadditivePair.charFun {i} := by
  rw [shapleyFormula_subadditivePair, subadditivePair_charFun_singleton]
  norm_num

private theorem subadditivePair_balancedGap :
    subadditivePair.charFun Set.univ <
      ∑ S : Finset (Fin 2), (if S.card = 1 then (1 : ℝ) else 0) * subadditivePair.charFun ↑S := by
  have hterm (S : Finset (Fin 2)) :
      (if S.card = 1 then (1 : ℝ) else 0) * subadditivePair.charFun ↑S =
        if S.card = 1 then 1 else 0 := by
    split_ifs with h
    · obtain ⟨a, rfl⟩ := card_eq_one.mp h
      rw [coe_singleton, subadditivePair_charFun_singleton, one_mul]
    · rw [zero_mul]
  have hc : (univ.filter fun S : Finset (Fin 2) => S.card = 1).card = 2 := by decide
  rw [sum_congr rfl fun S _ => hterm S, ← sum_filter, sum_const, hc, subadditivePair_charFun_univ]
  norm_num

/-- No allocation belongs to the core of `subadditivePair`. -/
theorem not_exists_isCoreAllocation_subadditivePair :
    ¬ ∃ x, IsCoreAllocation subadditivePair x := by
  intro h
  let B := univ.filter (fun S : Finset (Fin 2) => S.card = 1)
  have hw := isBalancedWeights_indicator (B := B) (by decide) (by decide)
  have hb := (isBalanced_iff_forall_isBalancedWeights _).1 ((bondareva_shapley _).1 h) _ hw
  exact (not_le.mpr subadditivePair_balancedGap) (by simpa [B] using hb)

/-- Some two-player game's Shapley value pays a player less than its standalone worth. -/
theorem exists_shapleyFormula_lt_charFun_singleton :
    ∃ (v : CoopGame (Fin 2)) (i : Fin 2), shapleyFormula v i < v.charFun {i} :=
  ⟨subadditivePair, 0, shapleyFormula_subadditivePair_lt 0⟩

end MathlibExt.GameTheory.ShapleyTwoPlayer
