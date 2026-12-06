/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExactCoalitionBlocking
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

open Finset MathlibExt.GameTheory MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted MathlibExt.GameTheory.Nucleolus

-- Two independent projects contribute 3 and −1. Exact division need not pay both nonnegative
-- amounts. Giving everything to the second participant preserves efficiency, not stability.
open Classical in
private noncomputable def projects : CoopGame (Fin 2) where
  charFun S := (if 0 ∈ S then 3 else 0) + (if 1 ∈ S then -1 else 0)
  empty := by simp

private def signedSplit (i : Fin 2) : ℝ := if i = 0 then 3 else -1
private def allToSecond (i : Fin 2) : ℝ := if i = 0 then 0 else 2

example : projects.charFun {0} = 3 ∧ projects.charFun Set.univ = 2 := by
  norm_num [projects]

example : IsCoreAllocation projects signedSplit := by
  constructor
  · norm_num [projects, signedSplit, Fin.sum_univ_two]
  · intro S
    have h : ∀ T : Finset (Fin 2), T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = univ := by decide
    rcases h S with rfl | rfl | rfl | rfl <;>
      norm_num [projects, signedSplit, Fin.sum_univ_two]

example (x : Fin 2 → ℝ) (hx : IsCoreAllocation projects x) :
    x ∈ imputations projects := hx.mem_imputations

example : allToSecond ∈ preimputations projects ∧ projects.toNTUGame.Blocks {0} allToSecond := by
  constructor
  · change (∑ i, allToSecond i) = projects.charFun Set.univ
    norm_num [projects, allToSecond, Fin.sum_univ_two]
  · apply (projects.blocks_iff_exact_division {0} allToSecond).mpr
    refine ⟨singleton_nonempty _, signedSplit, ?_, ?_⟩ <;> simp [signedSplit, projects, allToSecond]

-- At equality nobody in a singleton can be strictly better off; the empty coalition never blocks.
example : ¬ projects.toNTUGame.Blocks {0} signedSplit := by
  rw [projects.blocks_toNTUGame_iff]
  simp [projects, signedSplit]

example (v : CoopGame (Fin 0)) (x : Fin 0 → ℝ) : x ∈ imputations v := by
  refine (show IsCoreAllocation v x from ?_).mem_imputations
  have he : (Set.univ : Set (Fin 0)) = ∅ := Subsingleton.elim _ _
  refine ⟨by simp [he, v.empty], fun S => ?_⟩
  have hs : S = ∅ := Subsingleton.elim _ _
  simp [hs, v.empty]

-- With disposal, paying nothing is feasible for the grand coalition but not an exact division.
example : (fun _ : Fin 2 => (0 : ℝ)) ∈ projects.toNTUGame.feasible univ ∧
    (fun _ : Fin 2 => (0 : ℝ)) ∉ preimputations projects := by
  constructor
  · apply CoopGame.mem_feasible_toNTUGame.mpr
    norm_num [projects]
  · change ¬ (∑ _ : Fin 2, (0 : ℝ)) = projects.charFun Set.univ
    norm_num [projects]

-- Four players: the grand coalition is worth `4`, the triple `{0, 1, 2}` is worth `33 / 10`, and
-- every other coalition is worth `0`. The equal split `(1, 1, 1, 1)` is an imputation unblocked by
-- every coalition of size at most `2` and by every other triple or the grand coalition, yet blocked
-- uniquely by `{0, 1, 2}` through a strict exact division.
private noncomputable def largeBlocker : CoopGame (Fin 4) where
  charFun S := by
    classical
    exact if S = Set.univ then 4
      else if S = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) then 33 / 10
      else 0
  empty := by
    have h1 : (∅ : Set (Fin 4)) ≠ Set.univ := Set.empty_ne_univ
    have h2 : (∅ : Set (Fin 4)) ≠ (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := fun h => by
      have : (0 : Fin 4) ∈ (∅ : Set (Fin 4)) := by
        rw [h]
        simp
      exact this
    simp only [h1, h2, ite_false]

private theorem largeBlocker_coe (S : Finset (Fin 4)) :
    largeBlocker.charFun (S : Set (Fin 4)) =
      if S = univ then 4 else if S = {0, 1, 2} then 33 / 10 else 0 := by
  simp only [largeBlocker, ← coe_univ, coe_inj]

private def equalFour : Fin 4 → ℝ := fun _ => 1
private noncomputable def tripleWitness : Fin 4 → ℝ := fun _ => 11 / 10
private noncomputable def coreFour (i : Fin 4) : ℝ := if i = 3 then 7 / 10 else 11 / 10

-- `(1, 1, 1, 1)` is an imputation: it divides `v(N) = 4` and meets every singleton worth `0`.
example : equalFour ∈ imputations largeBlocker := by
  refine ⟨?_, fun i => ?_⟩
  · change (∑ i, equalFour i) = largeBlocker.charFun Set.univ
    rw [← coe_univ, largeBlocker_coe, Fin.sum_univ_four]
    norm_num [equalFour]
  · rw [← coe_singleton, largeBlocker_coe]
    have h1 : ({i} : Finset (Fin 4)) ≠ univ := by revert i; decide
    have h2 : ({i} : Finset (Fin 4)) ≠ {0, 1, 2} := by revert i; decide
    simp only [h1, h2, ite_false]
    norm_num [equalFour]

-- The triple `{0, 1, 2}` blocks `(1, 1, 1, 1)` via the strict exact division `(11/10, 11/10, 11/10)`.
example : largeBlocker.toNTUGame.Blocks {0, 1, 2} equalFour := by
  rw [largeBlocker.blocks_iff_exact_division]
  refine ⟨by decide, tripleWitness, ?_, ?_⟩
  · rw [largeBlocker_coe]
    have h1 : ({0, 1, 2} : Finset (Fin 4)) ≠ univ := by decide
    simp only [h1, ite_false, ite_true]
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
    norm_num [tripleWitness]
  · intro i hi
    norm_num [equalFour, tripleWitness]

-- Exactly `{0, 1, 2}` blocks `(1, 1, 1, 1)`: no empty coalition, singleton, pair, other triple, or
-- grand coalition blocks it.
private theorem largeBlocker_blocks_equalFour_iff (S : Finset (Fin 4)) :
    largeBlocker.toNTUGame.Blocks S equalFour ↔ S = {0, 1, 2} := by
  rw [largeBlocker.blocks_toNTUGame_iff, largeBlocker_coe]
  by_cases hU : S = univ
  · subst hU
    simp only [ite_true, Fin.sum_univ_four, equalFour]
    constructor
    · intro hlt
      norm_num at hlt
    · intro h
      exact absurd h (by decide)
  · by_cases hT : S = {0, 1, 2}
    · subst hT
      simp only [hU, ite_false, ite_true, iff_true]
      rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
      norm_num [equalFour]
    · simp only [hU, hT, ite_false, iff_false, not_lt]
      have : (∑ i ∈ S, equalFour i) = (S.card : ℝ) := by simp [equalFour]
      rw [this]
      exact Nat.cast_nonneg _

-- No coalition of size at most `2` blocks `(1, 1, 1, 1)`.
example (S : Finset (Fin 4)) (hS : S.card ≤ 2) :
    ¬ largeBlocker.toNTUGame.Blocks S equalFour := by
  rw [largeBlocker_blocks_equalFour_iff]
  rintro rfl
  norm_num at hS

-- Other triples and the grand coalition also do not block `(1, 1, 1, 1)`.
example : ¬ largeBlocker.toNTUGame.Blocks {0, 1, 3} equalFour ∧
    ¬ largeBlocker.toNTUGame.Blocks univ equalFour := by
  rw [largeBlocker_blocks_equalFour_iff, largeBlocker_blocks_equalFour_iff]
  decide

-- Because `{0, 1, 2}` blocks it, `(1, 1, 1, 1)` is not a core allocation.
example : ¬ IsCoreAllocation largeBlocker equalFour := by
  intro hx
  have hblk := (largeBlocker.blocks_toNTUGame_iff {0, 1, 2} equalFour).mp
    ((largeBlocker_blocks_equalFour_iff {0, 1, 2}).mpr rfl)
  exact not_le.mpr hblk (hx.2 {0, 1, 2})

-- `(11/10, 11/10, 11/10, 7/10)` is in the core, and hence is an imputation.
example : IsCoreAllocation largeBlocker coreFour ∧ coreFour ∈ imputations largeBlocker := by
  have hcore : IsCoreAllocation largeBlocker coreFour := by
    refine ⟨?_, fun S => ?_⟩
    · rw [← coe_univ, largeBlocker_coe, Fin.sum_univ_four]
      norm_num [coreFour]
    · rw [largeBlocker_coe]
      by_cases hU : S = univ
      · subst hU
        simp only [ite_true, Fin.sum_univ_four]
        norm_num [coreFour]
      · by_cases hT : S = {0, 1, 2}
        · subst hT
          simp only [hU, ite_false, ite_true]
          rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
          norm_num [coreFour]
        · simp only [hU, hT, ite_false]
          exact Finset.sum_nonneg fun i _ => by
            dsimp only [coreFour]
            split_ifs <;> norm_num
  exact ⟨hcore, hcore.mem_imputations⟩
