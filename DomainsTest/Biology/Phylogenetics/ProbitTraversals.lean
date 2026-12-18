/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.ProbitTraversals
import Mathlib.Tactic.NormNum

/-! # Single-tip and asymmetric phylogenetic probit traversals -/

open WantedExt.Biology.PhylogeneticProbitGradientWanted

private def leaf {n : ℕ} (i : Fin n) : BinaryTree (NodeData n) :=
  .node (some i, 0, 0) .nil .nil

private def fork : BinaryTree (NodeData 3) :=
  .node (none, 2, 1) (leaf 2) (.node (none, 1, 3) (leaf 0) (leaf 1))

private theorem good : WellFormed fork := by
  constructor
  · norm_num [fork, Admissible, leaf]
  · change [2, 0, 1].Perm ([0, 1, 2] : List (Fin 3))
    exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))

example (X : Fin 1 → Fin 1 → ℝ) (m : Fin 1 → ℝ) :
    (twoPass (leaf 0) X m 2).operations = 1 ∧
    (twoPass (leaf 0) X m 2).value = [(0, ⟨(2 : ℝ)⁻¹, m⟩)] ∧
    (evaluate (leaf 0) X m 2 1).operations = 5 := by
  exact ⟨rfl, rfl, rfl⟩

example (X : Fin 3 → Fin 2 → ℝ) (m : Fin 2 → ℝ) (κ : ℝ) :
    (postorder X fork).visits = 5 ∧ (twoPass fork X m κ).operations = 85 ∧
      (twoPass fork X m κ).value.map Prod.fst = [2, 0, 1] := by
  obtain ⟨hv, _, ho, ht⟩ := probit_traversals good X m κ
  exact ⟨hv, ho, ht⟩

example (X : Fin 3 → Fin 2 → ℝ) (m : Fin 2 → ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    (evaluate fork X m 1 H).operations = 124 := by
  rw [(probit_evaluation_cost good (by decide) X m 1 H).2.1, (probit_traversals good X m 1).2.2.1]
  norm_num

example (X : Fin 3 → Fin 2 → ℝ) (m : Fin 2 → ℝ) :
    ∀ a ∈ (twoPass fork X m 2).value, 0 < a.2.variance :=
  probit_tip_variance good.1 X m (by norm_num)

-- The right subtree has variance 3/4, and its branch back to the root has length 1.
-- Thus the left tip receives 2 + 1 / (1 + 4/7), not the result of swapping the lengths.
example (X : Fin 3 → Fin 2 → ℝ) (m : Fin 2 → ℝ) :
    ((twoPass fork X m 1).value.map (fun a => a.2.variance)).head? = some (29 / 11) := by
  norm_num [twoPass, fork, leaf, postorder, preorder, rootMessage, descend, combine]

example : ¬Admissible (.node (none, 0, 1) (leaf (0 : Fin 2)) (leaf 1)) := by
  simp [Admissible]
