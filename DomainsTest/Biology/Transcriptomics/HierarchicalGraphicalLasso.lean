/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Transcriptomics.HierarchicalGraphicalLasso

/-!
# Tests for hierarchical graphical lasso

A three-node fork with unit leaf matrices and a zero root checks the sample weights, the
absence of a diagonal sparsity penalty, and one coupling term per directed edge. A single
leaf with positive definite matrix `[[3, 2], [2, 3]]` checks that the off-diagonal penalty
counts both off-diagonal entries and neither diagonal entry.
-/

namespace DomainsTest.Biology.Transcriptomics.HierarchicalGraphicalLasso

open Domains.Biology.Transcriptomics.HierarchicalGraphicalLasso
open MathlibExt.Probability.Statistics.GaussianGraphicalModel (gaussLogLik)

private abbrev fork : Digraph (Fin 3) :=
  Digraph.mk' fun u v => (u == 0) && !(v == 0)

private theorem fork_leaves : fork.leaves = ({1, 2} : Finset (Fin 3)) := by decide

private theorem fork_parents (v : Fin 3) :
    fork.parentsOf v = if v = 0 then ∅ else {0} := by
  fin_cases v <;> decide

private def unitLeaves : LeafPrecisionFamily fork (Fin 1) where
  matrix v := if v = 0 then 0 else 1
  posDef_leaf := by
    intro v hv
    have h : v ≠ 0 := by
      rintro rfl
      exact (by decide : (0 : Fin 3) ∉ fork.leaves) hv
    rw [ite_eq_right h]
    exact Matrix.PosDef.one

example : unitLeaves.matrix 0 = 0 := by norm_num [unitLeaves]

example : objective fork (fun v => if v = 1 then 2 else 4) (fun _ => 1) (fun _ => 11) 3
    unitLeaves = -9 := by
  have he : ∀ i : Fin 1, Finset.univ.erase i = ∅ := by decide
  rw [objective, fork_leaves]
  norm_num [fork_parents, Fin.sum_univ_succ, gaussLogLik, unitLeaves, he]

private abbrev singleton : Digraph (Fin 1) := ⊥

private def allOnes : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1

private noncomputable def tilted : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + allOnes.conjTranspose * allOnes

private noncomputable def tiltedFamily : LeafPrecisionFamily singleton (Fin 2) where
  matrix _ := tilted
  posDef_leaf _ _ := Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self allOnes)

example : objective singleton (fun _ => 2) (fun _ => 1) (fun _ => 3) 1 tiltedFamily =
    objective singleton (fun _ => 2) (fun _ => 1) (fun _ => 0) 1 tiltedFamily - 12 := by
  have hl : singleton.leaves = Finset.univ := by decide
  have hp : ∀ v, singleton.parentsOf v = ∅ := by decide
  have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp only [objective, hl, hp, Finset.sum_empty, Finset.sum_const_zero, mul_zero, sub_zero]
  norm_num [Fin.sum_univ_succ, h0, h1, tiltedFamily, tilted, allOnes, Matrix.add_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]

end DomainsTest.Biology.Transcriptomics.HierarchicalGraphicalLasso
