/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.WeightedCographOrthology
import Mathlib.Tactic.FinCases

/-! # Tests for weighted orthology editing -/

open OrthologyEditing

-- The two-vertex graph has one unordered edge, not two ordered pairs. Both edit directions cost 7.
example : editCost (⊥ : SimpleGraph (Fin 2)) ⊤ (fun _ => 7) Finset.univ = 7 := by
  classical
  have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [h]
  simp [editCost, Finset.sym2_insert, symmDiff, sdiff_eq]
  rw [Finset.sum_insert (by decide)]
  simp

example : editCost (⊤ : SimpleGraph (Fin 2)) ⊥ (fun _ => 7) Finset.univ = 7 := by
  classical
  have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [h]
  simp [editCost, Finset.sym2_insert, symmDiff, sdiff_eq]
  rw [Finset.sum_insert (by decide)]
  simp

-- A one-species block of three genes lies outside the two-gene stopping case.
example : minWES (fun _ : Fin 3 => ()) ⊥ (fun _ => ⊤) Finset.univ = 0 := by
  apply minWES_eq_zero_of_one_species
  · simp
  · simp

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted

-- A concrete species tree with just one leaf; it has no speciation split at the root.
private def oneLeaf : RootedBinTree (Fin 1) where
  parent := fun _ => none
  root := 0
  parent_root := rfl
  parent_isSome := fun v h => (h (Subsingleton.elim v 0)).elim
  reach_root := fun v => ⟨0, congrArg some (Subsingleton.elim v 0)⟩
  binary := by simp

private theorem leafOnly (x : Fin 1) : oneLeaf.IsLeaf x := by
  classical
  simp [RootedBinTree.IsLeaf, RootedBinTree.children, oneLeaf]

-- A rooted binary gene tree with one internal root and three leaves below its two branches.
private def threeLeaves : RootedBinTree (Fin 5) where
  parent := fun i => if i = 0 then none else if i.val < 3 then some 0 else some 1
  root := 0
  parent_root := rfl
  parent_isSome := by decide
  reach_root := by
    intro v
    fin_cases v <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  binary := by
    have h : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
    intro u
    rw [h]
    fin_cases u <;> simp +decide [Finset.filter_insert]

open Classical in
example : minWEC oneLeaf (fun _ : {v // threeLeaves.IsLeaf v} => ⟨0, leafOnly 0⟩)
    ⊥ (fun _ => ⊤) = 0 := by
  apply minWEC_eq_zero_of_one_species oneLeaf _ threeLeaves (Equiv.refl _)
  simp
