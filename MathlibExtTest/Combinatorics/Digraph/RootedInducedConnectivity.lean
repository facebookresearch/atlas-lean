/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.RootedInducedConnectivity

/-! A disconnected DAG has two sources; in particular acyclicity alone does not give an origin. -/

@[expose] public section

private def discrete : Digraph Bool := ⊥

private theorem discrete_acyclic : discrete.IsAcyclic := by
  intro v p
  obtain ⟨u, -, h⟩ := Relation.TransGen.tail'_iff.1 p
  exact h

example : ¬ ∃! a : Bool, ∀ v, Relation.ReflTransGen discrete.Adj a v := by
  intro h
  obtain ⟨-, hs⟩ := discrete_acyclic.existsUnique_reachesAll_iff.1 h
  have hft : false = true := hs.unique (fun _ h ↦ h) (fun _ h ↦ h)
  cases hft

example : (discrete.vertexInduced (∅ : Set Bool)).IsAcyclic :=
  discrete_acyclic.vertexInduced _
