/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.NonBinaryUniversalTreeBased
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Boundary and spanning conditions for non-binary universal tree-based networks. -/

@[expose] public section

open Phylogenetics.UniversalNetwork

-- The ordinary degree-one convention does not give the isolated vertex a leaf.
example (G : SimpleGraph (Fin 1)) [DecidableRel G.Adj] (x : Fin 1) : G.degree x ≠ 1 := by
  have h : G = ⊥ := Subsingleton.elim ..
  subst G
  simp

-- A larger finite tree cannot rescue that convention by having just one degree-one vertex.
example {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.IsTree) : ¬ ∃! v, G.degree v = 1 := by
  rintro ⟨v, _, hu⟩
  obtain ⟨a, b, hab, ha, hb⟩ := h.exists_ne_and_degree_eq_one
  exact hab ((hu a ha).trans (hu b hb).symm)

-- An isolated base tree cannot be displayed as a *spanning* subdivision on two vertices.
example (N : Diagram 1) (hN : N.size = 2) :
    ¬ HasSpanningSubdivision UnrootedTree.singleton.diagram N := by
  rintro ⟨_, e, _, _, hz, hend, _⟩
  change e 0 + 1 = N.size at hend
  omega

-- Cutting the outgroup edge on two taxa gives one vertex; restoring it gives exactly one edge.
private def oneTaxon : Tree 1 where
  forks := 0
  nonempty := by decide
  parent := Fin.elim0
  earlier i := i.elim0
  branching i := i.elim0

-- The rooted target family includes the non-binary three-leaf star, not just binary trees.
private def ternaryStar : Tree 3 where
  forks := 1
  nonempty := by decide
  parent := fun _ => 0
  earlier i := by simp
  branching p := ⟨0, 1, by decide, Subsingleton.elim .., Subsingleton.elim ..⟩

example : HasSpanningSubdivision ternaryStar.diagram ternaryStar.diagram := by
  refine ⟨id, id, Set.bijOn_id _, strictMono_id, rfl, rfl, fun _ => rfl, ?_⟩
  intro p i _ h
  exact ⟨h, fun j h₁ h₂ => by change i < j at h₁; change j < i + 1 at h₂; omega⟩

example : (UnrootedTree.outgroup oneTaxon).diagram.arc 0 1 ∧
    (UnrootedTree.outgroup oneTaxon).diagram.arc 1 0 ∧
    (UnrootedTree.outgroup oneTaxon).diagram.label 0 ≠
      (UnrootedTree.outgroup oneTaxon).diagram.label 1 := by
  exact ⟨rfl, rfl, Nat.zero_ne_one⟩
