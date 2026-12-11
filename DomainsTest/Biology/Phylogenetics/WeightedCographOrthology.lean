/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.WeightedCographOrthology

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
