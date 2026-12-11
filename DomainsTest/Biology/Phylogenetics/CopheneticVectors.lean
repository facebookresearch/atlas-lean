/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.CopheneticVectors
import Mathlib.Order.Fin.Basic

/-! # Examples on one taxon and on a tree with nested taxa -/

@[expose] public section

namespace Phylogenetics.WeightedTree.Tests

-- The root is unlabelled and elementary. Changing the single edge weight is invisible to
-- the empty off-diagonal vector, but changes the diagonal and the isomorphism class.
private noncomputable def stem (w : ℝ) (hw : 0 < w) : WeightedTree 1 Bool where
  finite_vertices := inferInstance
  ancestors _ _ := le_total _ _
  depth v := if v then w else 0
  depth_root := rfl
  depth_strictMono := by
    intro a b h
    cases a <;> cases b <;> simp_all
  label := ⟨fun _ => true, fun _ _ _ => Subsingleton.elim ..⟩
  leaf_label := by
    intro v hv
    cases v
    · exact False.elim ((by decide : ¬ true ≤ false) (hv (show false ≤ true by decide)))
    · exact ⟨0, rfl⟩
  branch := by
    intro v hn hl
    cases v
    · exact (hn rfl).elim
    · exact (hl 0 rfl).elim

example (w : ℝ) (hw : 0 < w) : (stem w hw).copheneticValue 0 0 = w := rfl

example : ¬ (stem 1 zero_lt_one).Isomorphic (stem 2 zero_lt_two) := by
  intro h
  have hv := ((stem 1 zero_lt_one).copheneticVector_eq_iff_isomorphic _).mpr h
  have he := congrFun hv ⟨(0, 0), le_rfl⟩
  exact (by norm_num : (1 : ℝ) ≠ 2) he

example (i j : Fin 1) : ¬ i < j := by rw [Subsingleton.elim i j]; exact lt_irrefl _

-- Every vertex is labelled: taxon 0 is the root and an ancestor of taxon 1.
private noncomputable def nested : WeightedTree 2 (Fin 2) where
  finite_vertices := inferInstance
  ancestors _ _ := le_total _ _
  depth i := i.val
  depth_root := rfl
  depth_strictMono := fun _ _ h => Nat.cast_lt.mpr h
  label := Function.Embedding.refl _
  leaf_label v _ := ⟨v, rfl⟩
  branch v _ hl := (hl v rfl).elim

example : nested.copheneticValue 0 1 = 0 := rfl
example : nested.copheneticValue 1 1 = 1 := by norm_num [copheneticValue, nested]
example : copheneticDist ⟨0, Or.inl rfl⟩ nested nested = 0 := by simp [copheneticDist]

end Phylogenetics.WeightedTree.Tests
