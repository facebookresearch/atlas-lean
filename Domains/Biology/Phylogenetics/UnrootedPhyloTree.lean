/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Unrooted phylogenetic trees

The carrier `UnrootedPhyloTree` of unrooted phylogenetic trees: finite trees whose leaves are
exactly the labelled vertices, with distinct taxa on distinct leaves and every other vertex of
degree at least three (Tuffley and Steel 1997, Definition 1). It was moved unchanged out of
`WantedExt/Biology/ComputationalBiology/NoCommonMechanismParsimonyWanted.lean`, so that proved
libraries can use it.

Source: C. Tuffley and M. Steel, "Links between maximum likelihood and maximum parsimony under a
simple model of site substitution", Bulletin of Mathematical Biology 59 (1997) 581–607,
doi:10.1007/BF02459467, Definition 1.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

/-- An **unrooted phylogenetic tree** on the taxa `X`: a finite tree whose leaves (degree-one
vertices) are exactly the labelled vertices, distinct taxa getting distinct leaves, and whose
other vertices have degree at least three. -/
structure UnrootedPhyloTree (X : Type) : Type 1 where
  /-- The vertex type. -/
  V : Type
  /-- The vertex type is finite. -/
  [fintype : Fintype V]
  /-- The tree. -/
  G : SimpleGraph V
  /-- Adjacency is decidable (so that degrees are defined). -/
  [decRel : DecidableRel G.Adj]
  /-- `G` is a tree. -/
  isTree : G.IsTree
  /-- The leaf of each taxon. -/
  label : X → V
  /-- Distinct taxa have distinct leaves. -/
  label_injective : Function.Injective label
  /-- The leaves are exactly the labelled vertices. -/
  degree_eq_one_iff : ∀ v, G.degree v = 1 ↔ v ∈ Set.range label
  /-- Every unlabelled vertex has degree at least three. -/
  three_le_degree : ∀ v ∉ Set.range label, 3 ≤ G.degree v

attribute [instance] UnrootedPhyloTree.fintype UnrootedPhyloTree.decRel

end WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
