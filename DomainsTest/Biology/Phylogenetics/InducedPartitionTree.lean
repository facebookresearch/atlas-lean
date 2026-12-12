/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.InducedPartitionTree
import Mathlib.Combinatorics.SimpleGraph.Star
import Batteries.Tactic.Lint

/-!
# A three-leaf tree restricted to two leaves

Keeping leaves 0 and 1 deletes the edge to leaf 2 and sends the two remaining edges to one
nonempty image. This also tests reversal of the orientation used to describe the second split.
-/

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.InducedPartitionTreeWanted

namespace DomainsTest.Biology.Phylogenetics.PartitionEdge

private abbrev G := SimpleGraph.starGraph (3 : Fin 4)
private abbrev X := {i : Fin 4 // G.degree i = 1}
private abbrev star : UnrootedBinaryTree X where
  V := Fin 4
  G := G
  isTree := SimpleGraph.isTree_starGraph _
  label := Equiv.refl _
  degree_eq_three v hv := by
    have : v = 3 := by_contra fun hn => hv (SimpleGraph.degree_starGraph_of_ne_center hn)
    subst v; decide

private abbrev a : X := ⟨0, by decide⟩
private abbrev b : X := ⟨1, by decide⟩
private abbrev c : X := ⟨2, by decide⟩
private abbrev Y : Finset X := {a, b}
private theorem size : 2 ≤ Y.card := by decide

private theorem spoke (x : X) : star.G.Adj 3 x.val := by
  apply SimpleGraph.starGraph_center_adj
  intro h
  have hx := x.property
  rw [← h] at hx
  exact (by decide : G.degree 3 ≠ 1) hx

private theorem side (x : X) : edgeSide star 3 x.val = {x} := by
  ext i
  have hd : star.G.dist (star.label i) 3 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (spoke i).symm
  simp only [edgeSide, Finset.mem_filter, Finset.mem_univ, true_and, hd, Nat.lt_one_iff,
    Finset.mem_singleton]
  exact (star.isTree.connected.dist_eq_zero_iff).trans Subtype.ext_iff.symm

-- The excluded leaf has no image edge.
example : partitionEdgeMap star Y size ⟨s(3, c.val), spoke c⟩ = none := by
  apply ((partitionEdgeMap_spec star Y size 3 c.val (spoke c)).2.2.2.2.1).mpr
  left; rw [side]
  decide

-- Oppositely oriented surviving spokes become one edge, not two edges or no edge.
example : partitionEdgeMap star Y size ⟨s(3, a.val), spoke a⟩ ≠ none ∧
    partitionEdgeMap star Y size ⟨s(3, a.val), spoke a⟩ =
      partitionEdgeMap star Y size ⟨s(b.val, 3), (spoke b).symm⟩ := by
  constructor
  · intro h
    have hn := ((partitionEdgeMap_spec star Y size 3 a.val (spoke a)).2.2.2.2.1).mp h
    rw [← compl_edgeSide star (spoke a), side] at hn
    exact (by decide : ¬ (¬((({a} : Finset X).subtype (· ∈ Y)).Nonempty) ∨
      ¬((({a} : Finset X)ᶜ.subtype (· ∈ Y)).Nonempty))) hn
  · apply partitionEdgeMap_eq_of_side_eq
    rw [← compl_edgeSide star (spoke b), side, side]
    decide

-- The endpoint of the construction is an actual family, not a hypothesis supplying geometry.
example : IsInducedPartitionTree star Y
    ((inducedPartitionTrees X 2 (by decide) (fun _ => Y)).induced star 0 size) :=
  (inducedPartitionTrees X 2 (by decide) (fun _ => Y)).prune_suppress star 0 size

-- Importing clients can unfold the terrace predicates without a rewriting lemma.
section Terraces

variable {Z : Type} [Fintype Z] [DecidableEq Z] {k : ℕ} {parts : Fin k → Finset Z}
    (D : SupermatrixPartitionTrees Z k parts) (T₁ T₂ : UnrootedBinaryTree Z)

example (J : Finset (Fin k)) (hJ : ∀ j ∈ J, 2 ≤ (parts j).card) :
    PartialTerrace D J hJ T₁ T₂ ↔ J.Nonempty ∧ ∀ (j : Fin k) (hj : j ∈ J),
      (D.induced T₁ j (hJ j hj)).Iso (D.induced T₂ j (hJ j hj)) := Iff.rfl

example (hY : ∀ i, 2 ≤ (parts i).card) :
    FullTerrace D hY T₁ T₂ ↔ ∀ i, (D.induced T₁ i (hY i)).Iso (D.induced T₂ i (hY i)) := Iff.rfl

end Terraces

#print axioms inducedPartitionTrees
#print axioms partitionEdgeMap_spec
#print axioms partitionEdgeMap_eq_of_side_eq
#print axioms Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness.iso_of_edgeSplits_subset
#print axioms Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness.subtype_mem_edgeSplits_induced
#lint only unusedArguments in Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness
#lint only unusedArguments in Domains.Biology.Phylogenetics.InducedPartitionTree

end DomainsTest.Biology.Phylogenetics.PartitionEdge
