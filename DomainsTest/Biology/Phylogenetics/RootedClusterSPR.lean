/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.RootedClusterSPR
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Fintype.Powerset

open Domains.Biology.Phylogenetics.TreeOfBlobs.RootedBinaryNetwork
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

namespace DomainsTest.Biology.Phylogenetics.RootedClusterSPR

private abbrev X := Fin 6
private def leftTriple : Finset X := {0, 1, 2}
private def rightTriple : Finset X := {3, 4, 5}
private def cherryL (b : Bool) : Finset X := if b then {1, 2} else {0, 2}
private def cherryR (b : Bool) : Finset X := if b then {4, 5} else {3, 5}

private def tree (b : Bool) : Finset (Finset X) :=
  {Finset.univ, leftTriple, rightTriple, cherryL b, cherryR b} ∪
    Finset.univ.image (fun x : X => ({x} : Finset X))

private def H (b : Bool) : Set (Set X) := {A | ∃ C ∈ tree b, (C : Set X) = A}

-- Two rooted binary tree topologies, not just arbitrary set families.
private theorem binary (b : Bool) : IsBinaryHierarchy Finset.univ (tree b) := by
  cases b <;> simp only [IsBinaryHierarchy, Finset.nonempty_iff_ne_empty] <;> decide

private theorem laminar (b : Bool) :
    ∀ C ∈ H b, ∀ D ∈ H b, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
  rintro _ ⟨C, hc, rfl⟩ _ ⟨D, hd, rfl⟩
  rcases (binary b).2.2.2.1 C hc D hd with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.disjoint_coe.mpr h))

private def v (b : Bool) : (Set.univ : Set (Set (Set X))) := ⟨H b, trivial⟩

-- Changing both cherries cannot be one move. The crossing below the left pendant triple
-- persists on the right after contraction, for any choice of left representative.
example : ¬ (clusterSPRGraph Set.univ).Adj (v false) (v true) := by
  apply not_clusterSPRGraph_adj_of_crossings (H := v false) (K := v true)
    (laminar false) (laminar true) (B := (leftTriple : Set X)) ⟨leftTriple, by decide, rfl⟩
  · refine ⟨cherryL false, ⟨_, by decide, rfl⟩, cherryL true, ⟨_, by decide, rfl⟩,
      0, by decide, 1, by decide, 2, by decide, ?_⟩
    decide
  · intro b _
    refine ⟨cherryR false, ⟨_, by decide, rfl⟩, cherryR true, ⟨_, by decide, rfl⟩,
      3, Or.inr (by decide), 4, Or.inr (by decide), 5, Or.inr (by decide), ?_⟩
    decide

end DomainsTest.Biology.Phylogenetics.RootedClusterSPR
