/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.RootedClusterSPR
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Fin.VecNotation

open Domains.Biology.Phylogenetics.TreeOfBlobs.RootedBinaryNetwork
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

namespace DomainsTest.Biology.Phylogenetics.RootedClusterSPR

private abbrev X := Fin 6
private def leftTriple : Finset X := {0, 1, 2}
private def rightTriple : Finset X := {3, 4, 5}
private def cherryL (b : Bool) : Finset X := if b then {1, 2} else {0, 2}
private def cherryR (b : Bool) : Finset X := if b then {4, 5} else {3, 5}

private def nodes (b : Bool) : Fin 11 → Finset X :=
  ![Finset.univ, leftTriple, rightTriple, cherryL b, cherryR b, {0}, {1}, {2}, {3}, {4}, {5}]

private def tree (b : Bool) : Finset (Finset X) := Finset.univ.image (nodes b)

private def H (b : Bool) : Set (Set X) := {A | ∃ C ∈ tree b, (C : Set X) = A}

-- Two rooted binary tree topologies, not just arbitrary set families. Enumerate the eleven
-- nodes of each tree rather than quantifying over all possible families of subsets.
private theorem binary (b : Bool) : IsBinaryHierarchy Finset.univ (tree b) := by
  have mem (i : Fin 11) : nodes b i ∈ tree b := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have nonempty : ∀ i, nodes b i ≠ ∅ := by cases b <;> decide
  have leaves : ∀ x : X, ∃ i, nodes b i = {x} := by cases b <;> decide
  have lam : ∀ i j, nodes b i ⊆ nodes b j ∨ nodes b j ⊆ nodes b i ∨
      Disjoint (nodes b i) (nodes b j) := by cases b <;> decide
  have branch : ∀ i, 1 < (nodes b i).card → ∃ j k,
      Disjoint (nodes b j) (nodes b k) ∧ nodes b j ∪ nodes b k = nodes b i := by
    cases b <;> decide
  refine ⟨mem 0, ?_, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨Finset.nonempty_iff_ne_empty.mpr (nonempty i), Finset.subset_univ _⟩
  · intro x _
    obtain ⟨i, hi⟩ := leaves x
    exact hi ▸ mem i
  · intro C hC D hD
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hD
    exact lam i j
  · intro C hC hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨j, k, hd, he⟩ := branch i hc
    exact ⟨_, mem j, _, mem k, hd, he⟩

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
