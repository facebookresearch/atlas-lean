/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExactCoalitionBlocking
import Mathlib.Algebra.BigOperators.Fin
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
