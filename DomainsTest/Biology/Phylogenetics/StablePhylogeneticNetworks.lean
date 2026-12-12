/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.StablePhylogeneticNetworks
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open DAGUnfolding StablePhylogenetics

-- Two different tree vertices feed exactly the same two reticulations. This is a compressed
-- binary network but is unstable: its path tree repeats the same labelled cherry at both forks.
private def twinForks : Network (Fin 5) Bool :=
  Network.flat {
    label := ![none, none, none, some false, some true]
    next := ![{1, 2}, {3, 4}, {3, 4}, 0, 0]
    wf := by
      apply Subrelation.wf _ (measure (fun i : Fin 5 => 5 - i.val)).wf
      intro a b
      exact (by decide : ∀ a b : Fin 5,
        a ∈ (![{1, 2}, {3, 4}, {3, 4}, 0, 0] b : Multiset (Fin 5)) →
        5 - a.val < 5 - b.val) a b } 0

private theorem twinResolved : twinForks.SemiResolved := by
  have rooted : twinForks.Rooted := by
    intro v
    have p : Relation.ReflTransGen (fun a b => b ∈ twinForks.dag.next a) twinForks.root 1 :=
      .single (by decide)
    fin_cases v
    · exact .refl
    · exact p
    · exact .single (by decide)
    · exact p.tail (by decide)
    · exact p.tail (by decide)
  have hp : twinForks.IsPhylogenetic :=
    Network.flat_phylogenetic twinForks.dag 0 rooted (by decide) (by decide) (by decide)
      (by decide) (by unfold ExistsUnique; decide) (by decide)
  exact ⟨hp, by unfold Network.HasSemiResolvedDegrees; decide⟩

example : twinForks.Compressed ∧ ¬twinForks.Stable twinResolved := by
  refine ⟨fun _ => ⟨PEmpty.elim⟩, ?_⟩
  intro hs
  have irr := ((twinForks.stable_iff_compressed_irreducible twinResolved).1 hs).2
  have eqv : twinForks.dag.unfold 1 = twinForks.dag.unfold 2 :=
    (twinForks.dag.unfold_eq_iff 1 2).2 ⟨rfl, rfl⟩
  have iso := (Shape.isomorphic_iff_normalize_eq ..).2 (congrArg Shape.normalize eqv)
  exact (by decide : (1 : Fin 5) ≠ 2) (irr 1 2 (by decide) (by decide) iso)

private noncomputable def twinTree : BinaryMUL Bool where
  toResolvedMUL := twinForks.resolvedUnfolding twinResolved
  rootBinary := by
    change (twinForks.dag.unfold 0).children.card = 2
    rw [twinForks.dag.children_unfold, Multiset.card_map]; rfl

-- These are different occurrences at a common parent. Folding produces parallel arcs.
example : (fold twinTree.toResolvedMUL).IsXNetwork ∧
    (fold twinTree.toResolvedMUL).HasSemiResolvedDegrees ∧
    ¬(fold twinTree.toResolvedMUL).Simple := by
  have ⟨xnet, degrees⟩ := fold_isXNetwork_and_degrees twinTree.toResolvedMUL
  refine ⟨xnet, degrees, fun simple => ?_⟩
  have h : (fold twinTree.toResolvedMUL).IsPhylogenetic := ⟨xnet, simple⟩
  have nodup := ((fold_isPhylogenetic_iff_noIsomorphicSiblings twinTree).1 h) _ .refl
  change ((twinForks.dag.unfold 0).children.map Shape.normalize).Nodup at nodup
  rw [twinForks.dag.children_unfold] at nodup
  have clash : twinForks.dag.unfold 1 = twinForks.dag.unfold 2 :=
    (twinForks.dag.unfold_eq_iff 1 2).2 ⟨rfl, rfl⟩
  change (Shape.normalize (twinForks.dag.unfold 1) ::ₘ
    {Shape.normalize (twinForks.dag.unfold 2)}).Nodup at nodup
  simp [clash] at nodup

-- The shared leaf in this three-taxon diamond has a genuine reticulation parent. Both other
-- children of its two parents are ordinary leaves, so tree-sibling is not vacuous here.
private def diamond : Network (Fin 6) (Fin 3) :=
  Network.flat {
    label := ![none, none, none, some 0, some 1, some 2]
    next := ![{1, 2}, {3, 5}, {4, 5}, 0, 0, 0]
    wf := by
      apply Subrelation.wf _ (measure (fun i : Fin 6 => 6 - i.val)).wf
      intro a b
      exact (by decide : ∀ a b : Fin 6,
        a ∈ (![{1, 2}, {3, 5}, {4, 5}, 0, 0, 0] b : Multiset (Fin 6)) →
        6 - a.val < 6 - b.val) a b } 0

private theorem diamond_terminal : ∀ t : Fin 6, diamond.HasTerminal t ↔ t = 5 := by
  have empty (t : Fin 6) : ¬Nonempty (diamond.stack t) := by rintro ⟨h⟩; cases h
  simp only [Network.HasTerminal, empty, false_or]; decide

private theorem diamond_port (u t : Fin 6) :
    diamond.Adj (.inl u) (diamond.portVertex ⟨t, none⟩) ↔ t ∈ diamond.dag.next u := by
  have pos {V X : Type} (B : Branching V X) (a b : V) :
      0 < multiplicity B a b ↔ b ∈ B.next a := by classical exact Multiset.count_pos
  rw [diamond.adj_port_iff]
  constructor
  · rintro ⟨i, _⟩
    exact (pos diamond.dag u t).mp (Nat.zero_lt_of_lt i.isLt)
  · intro h
    exact ⟨⟨0, (pos diamond.dag u t).mpr h⟩, rfl⟩

example : ∃ h : diamond.Binary, diamond.HasTerminal 5 ∧ diamond.TreeSibling ∧
    diamond.Stable h.toSemiResolved := by
  have rooted : diamond.Rooted := by
    intro v
    have a : Relation.ReflTransGen (fun p q => q ∈ diamond.dag.next p) diamond.root 1 :=
      .single (by decide)
    have b : Relation.ReflTransGen (fun p q => q ∈ diamond.dag.next p) diamond.root 2 :=
      .single (by decide)
    fin_cases v
    · exact .refl
    · exact a
    · exact b
    · exact a.tail (by decide)
    · exact b.tail (by decide)
    · exact a.tail (by decide)
  have hp : diamond.IsPhylogenetic := Network.flat_phylogenetic diamond.dag 0 rooted
    (by decide) (by decide) (by decide) (by decide) (by unfold ExistsUnique; decide) (by decide)
  have ht := (diamond_terminal 5).2 rfl
  have e : diamond.portVertex ⟨5, none⟩ = .inr (.inl ⟨5, ht⟩) := by simp [Network.portVertex, ht]
  have hc : diamond.Compressed := fun _ => ⟨PEmpty.elim⟩
  have bin : diamond.Binary := by
    refine ⟨⟨hp, by unfold Network.HasSemiResolvedDegrees; decide⟩, by decide, ?_⟩
    rintro (⟨t, ht'⟩ | ⟨t, h⟩)
    · obtain rfl := (diamond_terminal t).1 ht'
      refine ⟨.inl 1, .inl 2, by simp, ?_⟩
      rintro (u | k)
      · rw [← e, diamond_port]
        simp only [Sum.inl.injEq]
        exact (by decide : ∀ u : Fin 6, 5 ∈ diamond.dag.next u ↔ u = 1 ∨ u = 2) u
      · simp [((diamond.compressed_iff_no_reticulation_arc).1 hc) k]
    · exact nomatch h
  have sib : diamond.TreeSibling := by
    rintro (⟨t, ht'⟩ | ⟨t, h⟩)
    · obtain rfl := (diamond_terminal t).1 ht'
      have direct : ¬diamond.HasTerminal 3 := fun h => (by decide : (3 : Fin 6) ≠ 5)
        ((diamond_terminal 3).1 h)
      have a : diamond.portVertex ⟨3, none⟩ = .inl 3 := by simp [Network.portVertex, direct]
      exact ⟨.inl 1, 3, e ▸ (diamond_port 1 5).2 (by decide), a ▸ (diamond_port 1 3).2 (by decide)⟩
    · exact nomatch h
  exact ⟨bin, ht, sib, diamond.stable_of_binary_compressed_treeSibling bin hc sib⟩

-- Incidences of the two three-parent reticulations in the four-taxon diagram.
example : ∀ u : Fin 11, (8 ∈ fourTaxonTwins.dag.next u ↔ u = 3 ∨ u = 5 ∨ u = 6) ∧
    (9 ∈ fourTaxonTwins.dag.next u ↔ u = 2 ∨ u = 5 ∨ u = 6) := by decide

-- The three distinct reticulation pairs distinguish all three non-root parents.
example : threePairNetwork.dag.next 2 = {6, 7} ∧ threePairNetwork.dag.next 3 = {5, 6} ∧
    threePairNetwork.dag.next 4 = {5, 7} := by decide

-- Trace the actual two arcs of the non-compressed stack down to leaf c.
example : ∃ a b, serialHybridNetwork.Adj (.inr a) (.inr b) ∧
    serialHybridNetwork.Adj (.inr b) (.inl 6) := by
  let N := serialHybridNetwork
  have ht : N.HasTerminal 6 := Or.inl ⟨⟨rfl⟩⟩
  refine ⟨.inr ⟨6, ⟨rfl⟩⟩, .inl ⟨6, ht⟩, ?_, rfl⟩
  change (.inr (.inl ⟨6, ht⟩) : N.Vertex) = N.portVertex ⟨6, none⟩
  simp [Network.portVertex, ht]
