/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Maximum character probability on unrooted phylogenetic trees

This module defines unrooted phylogenetic trees and proves Theorem 1 for unrooted trees: for
`r ≥ 2` states, the maximum character probability over `0 ≤ p e ≤ (r - 1) / r` is attained and
equals `r ^ (-(l(χ, T) + 1))`. An unrooted tree with a taxon is a rooted tree at any labelled
vertex, so the rooted case gives the maximum; every unrooted tree has a taxon. The existing
declaration names are kept for compatibility with the pinned interface.

Sources: C. Tuffley and M. Steel, "Links between maximum likelihood and maximum parsimony under a
simple model of site substitution", Bulletin of Mathematical Biology 59 (1997) 581–607,
doi:10.1007/BF02459467, Definitions 1–2, equations (1)–(3), (13), Theorem 1.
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

private theorem unrooted_taxa_nonempty {X : Type} (T : UnrootedPhyloTree X) :
    Nonempty X := by
  classical
  by_contra hX
  have hrange : ∀ v, v ∉ Set.range T.label := by
    rintro v ⟨x, _⟩
    exact hX ⟨x⟩
  have hdegree : ∀ v, 2 ≤ T.G.degree v := by
    intro v
    exact le_trans (by decide) (T.three_le_degree v (hrange v))
  have hsum : (∑ v : T.V, 2) ≤ ∑ v : T.V, T.G.degree v :=
    Finset.sum_le_sum (fun v _ => hdegree v)
  have ht := T.isTree.card_edgeFinset
  have hd := T.G.sum_degrees_eq_twice_card_edges
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

variable {X S : Type} [Fintype S]

/-- **Theorem 1, unrooted** (Tuffley and Steel 1997, equation (13)): for an `r`-state character
`χ` (`r ≥ 2`) on an unrooted phylogenetic tree `T`, the maximum of `P[χ | T, p]` over the
parameter box is `r ^ (-(l(χ, T) + 1))`.

Source: Tuffley and Steel (1997), Theorem 1. -/
public theorem isGreatest_charProb_unrooted (hS : 2 ≤ Fintype.card S)
    (T : UnrootedPhyloTree X) (χ : X → S) :
    IsGreatest {P | ∃ p, InBox (S := S) T.G p ∧ P = charProb T.G T.label p χ}
      (((Fintype.card S : ℝ) ^ (charLength T.G T.label χ + 1))⁻¹) := by
  obtain ⟨x₀⟩ := unrooted_taxa_nonempty T
  exact isGreatest_charProb_rooted hS
    { V := T.V
      G := T.G
      isTree := T.isTree
      label := T.label
      root := T.label x₀
      label_injective := T.label_injective
      degree_label := fun x => (T.degree_eq_one_iff (T.label x)).mpr ⟨x, rfl⟩
      three_le_degree := fun v hv _ => T.three_le_degree v hv
      two_le_degree_root := fun h => absurd ⟨x₀, rfl⟩ h } χ

end WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
