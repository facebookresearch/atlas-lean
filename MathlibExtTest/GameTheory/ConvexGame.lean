/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ConvexGame
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Finset MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.BondarevaShapleyWanted
open MetaMathlibExt.SetFunction

/-! ### Two complements: convex, and the core is the whole efficient segment -/

private def ord01 : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)

private def ord10 : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := ord01.trans (Equiv.swap 0 1)

open Classical in
private noncomputable def pairGame : CoopGame (Fin 2) where
  charFun S := if (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S then 1 else 0
  empty := by simp

private theorem pairGame_isConvex : pairGame.IsConvex := by
  intro S T
  by_cases h0S : (0 : Fin 2) ∈ S <;> by_cases h1S : (1 : Fin 2) ∈ S <;>
    by_cases h0T : (0 : Fin 2) ∈ T <;> by_cases h1T : (1 : Fin 2) ∈ T <;>
    simp [pairGame, h0S, h1S, h0T, h1T]

-- The same game through the marginal-returns formulation.
example : IsSupermodularOn pairGame.charFun Set.univ :=
  CoopGame.isConvex_iff_isSupermodularOn.mp pairGame_isConvex

-- Both marginal vectors are in the core.
example : IsCoreAllocation pairGame (marginalVector pairGame ord01) ∧
    IsCoreAllocation pairGame (marginalVector pairGame ord10) :=
  ⟨pairGame_isConvex.isCoreAllocation_marginalVector ord01,
    pairGame_isConvex.isCoreAllocation_marginalVector ord10⟩

-- The Shapley value, computed from the subset formula, is `(1/2, 1/2)`.
private theorem pairGame_shapley (i : Fin 2) : shapleyFormula pairGame i = 1 / 2 := by
  rw [shapleyFormula_apply]
  have h : ∀ j : Fin 2, (univ.filter fun S : Finset (Fin 2) => j ∈ S) = {{j}, univ} := by
    decide
  have hne : ∀ j : Fin 2, ({j} : Finset (Fin 2)) ≠ univ := by decide
  rw [h i, sum_pair (hne i)]
  fin_cases i <;> norm_num [pairGame, shapleyWeight, Fintype.card_fin, Nat.factorial]

-- The average lies in the core, as the theorem says; one order alone pays `(0, 1)`.
example : IsCoreAllocation pairGame (shapleyFormula pairGame) ∧
    shapleyFormula pairGame 0 ≠ marginalVector pairGame ord01 0 := by
  refine ⟨pairGame_isConvex.isCoreAllocation_shapleyFormula, ?_⟩
  have h0 : predecessors ord01 0 = ∅ := by decide
  rw [pairGame_shapley]
  simp [marginalVector, pairGame, h0]

/-! ### A signed additive game: convex without being monotone -/

open Classical in
private noncomputable def signedGame : CoopGame (Fin 2) where
  charFun S := (if (0 : Fin 2) ∈ S then 3 else 0) + (if (1 : Fin 2) ∈ S then -1 else 0)
  empty := by simp

private theorem signedGame_isConvex : signedGame.IsConvex := by
  intro S T
  by_cases h0S : (0 : Fin 2) ∈ S <;> by_cases h1S : (1 : Fin 2) ∈ S <;>
    by_cases h0T : (0 : Fin 2) ∈ T <;> by_cases h1T : (1 : Fin 2) ∈ T <;>
    norm_num [signedGame, h0S, h1S, h0T, h1T]

-- Player `1` alone is worth less than nobody.
example : signedGame.charFun {1} < signedGame.charFun ∅ := by
  simp [signedGame]

-- Its marginal vector pays the stand-alone worths `(3, -1)` and is a core allocation.
example : marginalVector signedGame ord01 0 = 3 ∧ marginalVector signedGame ord01 1 = -1 ∧
    IsCoreAllocation signedGame (marginalVector signedGame ord01) := by
  have h0 : predecessors ord01 0 = ∅ := by decide
  have h1 : predecessors ord01 1 = {0} := by decide
  refine ⟨by simp [marginalVector, signedGame, h0], by simp [marginalVector, signedGame, h1],
    signedGame_isConvex.isCoreAllocation_marginalVector ord01⟩

/-! ### Two out of three: not convex, and a marginal vector outside the core -/

open Classical in
private noncomputable def majority : CoopGame (Fin 3) where
  charFun S := if ((0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S) ∨ ((0 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S) ∨
    ((1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S) then 1 else 0
  empty := by simp

-- The pairs `{0, 1}` and `{1, 2}` violate the lattice inequality.
example : ¬ majority.IsConvex := by
  intro h
  have := h {0, 1} {1, 2}
  have hu : ({0, 1} : Set (Fin 3)) ∪ {1, 2} = {0, 1, 2} := by
    ext x; fin_cases x <;> simp
  have hi : ({0, 1} : Set (Fin 3)) ∩ {1, 2} = {1} := by
    ext x; fin_cases x <;> simp
  rw [hu, hi] at this
  norm_num [majority] at this

private def ord012 : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)

-- The order `0, 1, 2` pays `(0, 1, 0)`, and the pair `{0, 2}` blocks it.
example : ¬ IsCoreAllocation majority (marginalVector majority ord012) := by
  rintro ⟨-, h⟩
  have h02 := h {0, 2}
  have hp0 : predecessors ord012 0 = ∅ := by decide
  have hp2 : predecessors ord012 2 = {0, 1} := by decide
  rw [sum_pair (by decide)] at h02
  norm_num [marginalVector, majority, hp0, hp2] at h02

-- Without convexity, the core theorem's hypothesis fails through the marginal-returns form too.
example : ¬ IsSupermodularOn majority.charFun Set.univ := by
  intro h
  have := h (P₁ := {0}) (P₂ := {0, 1}) (e := 2) (by simp) (Set.subset_univ _) (Set.mem_univ _)
    (by simp)
  norm_num [majority] at this
