/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.Logic.Relation.FiniteReachability
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity

/-!
# Soft Robinson–Foulds distance and cluster containment

Choosing one incoming edge at every reticulation gives a spanning tree, but not yet a
phylogenetic tree: some branches can lead to no labelled leaf. We count only children that
survive pruning. After pruning, suppression removes the non-root vertices with one child.
Only binary displayed trees contribute, and clusters exclude both the empty and the full taxon
set. In particular, a network's soft clusters are not necessarily a hierarchy.

`softRF_eq_half_disagreements` counts the taxon subsets for which the two cluster containment
problems have different answers. Distances are rational: one additional soft cluster costs one
half. Zero distance identifies the soft-cluster families, not necessarily the networks.

## References

* B. Lu, L. Zhang and H. W. Leong, *A program to compute the soft Robinson–Foulds distance
  between phylogenetic networks*, BMC Genomics 18 (Suppl. 2), 111 (2017),
  https://doi.org/10.1186/s12864-017-3500-5.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.SoftRobinsonFoulds

open Finset
open scoped symmDiff

/-- A rooted phylogenetic network on taxa `X` and finitely many vertices `V`. Its parent sets
form an acyclic digraph; the root is its only vertex without a parent. The taxa label the sinks
bijectively. A vertex with two or more parents has exactly one child; there is no upper bound on
its number of parents or on the number of children of a tree vertex. Unary tree nodes are allowed.

Sources: Lu, Zhang and Leong (2017), “Concepts and notation”, doi:10.1186/s12864-017-3500-5. -/
structure ClusterNetwork (X V : Type*) [Fintype V] [DecidableEq V] where
  /-- The incoming neighbors of a vertex.

  Sources: Lu, Zhang and Leong (2017), “Concepts and notation”, doi:10.1186/s12864-017-3500-5. -/
  parents : V → Finset V
  /-- The unique source of the network.

  Sources: Lu, Zhang and Leong (2017), “Concepts and notation”, doi:10.1186/s12864-017-3500-5. -/
  root : V
  /-- Only the root has no incoming edge.

  Sources: Lu, Zhang and Leong (2017), “Concepts and notation”, doi:10.1186/s12864-017-3500-5. -/
  source_iff : ∀ v, parents v = ∅ ↔ v = root
  /-- Directed edges from parents to children form no cycle.

  Sources: Lu, Zhang and Leong (2017), “Concepts and notation”, doi:10.1186/s12864-017-3500-5. -/
  acyclic : (Digraph.mk fun u v ↦ u ∈ parents v).IsAcyclic
  /-- Taxa label exactly the vertices with no children, each once.

  Sources: Lu, Zhang and Leong (2017), “Concepts and notation”, doi:10.1186/s12864-017-3500-5. -/
  label : X ≃ {v : V // ∀ w : V, v ∉ parents w}
  /-- Every reticulation has exactly one outgoing edge.

  Sources: Lu, Zhang and Leong (2017), “Concepts and notation”, doi:10.1186/s12864-017-3500-5. -/
  reticulation_child : ∀ v, 1 < (parents v).card → (univ.filter (fun w ↦ v ∈ parents w)).card = 1

namespace ClusterNetwork

/-- A switching of a finite rooted phylogenetic network chooses one of the actual parents of
**each** non-root vertex. At an in-degree-one vertex there is no choice.

Sources: Lu, Zhang and Leong (2017), “Concepts and notation”, doi:10.1186/s12864-017-3500-5. -/
abbrev Switching {X V : Type*}
    [Fintype V] [DecidableEq V]
    (N : ClusterNetwork X V) := (v : {w : V // w ≠ N.root}) → ↥(N.parents v)

/-- The parents after switching a finite rooted phylogenetic network: none at the root and the
singleton containing the chosen parent everywhere else.

Sources: Lu, Zhang and Leong (2017), “Concepts and notation”, doi:10.1186/s12864-017-3500-5. -/
def switchedParents {X V : Type*}
    [Fintype V] [DecidableEq V]
    (N : ClusterNetwork X V) (p : N.Switching) (v : V) : Finset V :=
  if h : v = N.root then ∅ else {(p ⟨v, h⟩).val}

/-- Any switching of a finite rooted phylogenetic network leaves a spanning tree at its root:
there is no cycle, the root has no parent, every other vertex has exactly one parent, and every
vertex is reachable from the root. This is before pruning dead branches and suppressing unary
vertices.

Sources: Derived here from Lu, Zhang and Leong (2017), “Concepts and notation”,
doi:10.1186/s12864-017-3500-5. -/
theorem switchedParents_isRootedTree {X V : Type*} [Fintype V] [DecidableEq V]
    (N : ClusterNetwork X V) (p : N.Switching) :
    (Digraph.mk fun a b ↦ a ∈ N.switchedParents p b).IsRootedTree N.root := by
  let G : Digraph V := ⟨fun a b ↦ a ∈ N.switchedParents p b⟩
  have sub : ∀ a b, G.Adj a b → a ∈ N.parents b := by
    intro a b hab
    by_cases hb : b = N.root
    · simp [G, switchedParents, hb] at hab
    · have ha : a = (p ⟨b, hb⟩).val := by simpa [G, switchedParents, hb] using hab
      rw [ha]
      exact (p ⟨b, hb⟩).property
  have ac : G.IsAcyclic := Digraph.isAcyclic_of_le sub N.acyclic
  refine ⟨ac, ?_, ?_, ?_⟩
  · simp [switchedParents]
  · intro v hv
    exact ⟨(p ⟨v, hv⟩).val, by simp [switchedParents, hv],
      fun u hu ↦ by simpa [switchedParents, hv] using hu⟩
  · intro v
    induction v using (Digraph.isAcyclic_iff_wellFounded.mp ac).induction with
    | h v ih =>
      by_cases hv : v = N.root
      · subst v
        exact .refl
      · have edge : G.Adj (p ⟨v, hv⟩).val v := by simp [G, switchedParents, hv]
        exact (ih _ edge).tail edge

/-- Given a finite rooted network with finitely many labelled taxa, parent sets `P` on its
vertices and a vertex `v`, these are the taxa reachable from `v` along the edges of `P`.
Paths of length zero count, so a labelled leaf reaches its own label.

Sources: Lu, Zhang and Leong (2017), “Concepts and notation”, doi:10.1186/s12864-017-3500-5. -/
def taxaBelow {X V : Type*} [Fintype X]
    [Fintype V] [DecidableEq V]
    (N : ClusterNetwork X V) (P : V → Finset V) (v : V) : Finset X :=
  letI := Relation.decidableReflTransGen (fun a b ↦ a ∈ P b)
  univ.filter fun x ↦ Relation.ReflTransGen (fun a b ↦ a ∈ P b) v (N.label x).val

/-- For a finite rooted network on finite taxa, `x` is below `v` for parent sets `P` exactly
when there is a path (possibly of length zero) from `v` to the leaf labelled `x` in `P`.

Sources: Lu, Zhang and Leong (2017), “Concepts and notation”, doi:10.1186/s12864-017-3500-5. -/
theorem mem_taxaBelow {X V : Type*} [Fintype X]
    [Fintype V] [DecidableEq V]
    (N : ClusterNetwork X V) (P : V → Finset V) (v : V) (x : X) :
    x ∈ N.taxaBelow P v ↔ Relation.ReflTransGen (fun a b ↦ a ∈ P b) v (N.label x).val := by
  simp [taxaBelow]

/-- The children of `v` surviving pruning in a switching `p` of a finite rooted network on
finite taxa: they retain the edge from `v` and reach at least one labelled leaf.

Sources: Lu, Zhang and Leong (2017), “Concepts and notation”, doi:10.1186/s12864-017-3500-5. -/
def liveChildren {X V : Type*} [Fintype X]
    [Fintype V] [DecidableEq V]
    (N : ClusterNetwork X V) (p : N.Switching) (v : V) : Finset V :=
  univ.filter fun w ↦ v ∈ N.switchedParents p w ∧ (N.taxaBelow (N.switchedParents p) w).Nonempty

/-- For a finite rooted network on finite taxa, the switchings that yield a binary phylogenetic
tree after pruning and suppression. Every vertex has at most two surviving children, and the root
has exactly two. Thus a network consisting of a single labelled root displays no binary tree.

Sources: Lu, Zhang and Leong (2017), “Concepts and notation”, doi:10.1186/s12864-017-3500-5. -/
def displayingSwitchings {X V : Type*} [Fintype X]
    [Fintype V] [DecidableEq V]
    (N : ClusterNetwork X V) : Finset N.Switching :=
  univ.filter fun p ↦ (∀ v, (N.liveChildren p v).card ≤ 2) ∧ (N.liveChildren p N.root).card = 2

/-- For a finite rooted network on finite taxa, parent sets `P` and a selected set of vertices,
collect their distinct nonempty proper sets of reachable taxa.

Sources: Lu, Zhang and Leong (2017), “Concepts and notation”, doi:10.1186/s12864-017-3500-5. -/
def properClusters {X V : Type*} [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V]
    (N : ClusterNetwork X V) (P : V → Finset V) (nodes : Finset V) :
    Finset (Finset X) :=
  (nodes.image (N.taxaBelow P)).filter fun B ↦ B.Nonempty ∧ B ≠ univ

/-- The hard clusters of a finite rooted network on finite taxa are the nonempty proper sets
of descendant taxa of its non-reticulation vertices, using all edges simultaneously.

Sources: Lu, Zhang and Leong (2017), “Background” and “Concepts and notation”,
doi:10.1186/s12864-017-3500-5. -/
def hardClusters {X V : Type*} [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V]
    (N : ClusterNetwork X V) : Finset (Finset X) :=
  properClusters N N.parents (univ.filter fun v ↦ (N.parents v).card ≤ 1)

/-- The soft clusters of a finite rooted network on finite taxa are the union, over switchings
that display a binary tree, of the nonempty proper sets of descendant taxa at surviving nodes.
Dead vertices contribute no taxa; non-root unary vertices are suppressed. Multiplicity across
vertices or across displayed trees does not count.

Sources: Lu, Zhang and Leong (2017), “Concepts and notation”, doi:10.1186/s12864-017-3500-5. -/
def softClusters {X V : Type*} [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V]
    (N : ClusterNetwork X V) : Finset (Finset X) :=
  N.displayingSwitchings.biUnion fun p ↦ properClusters N (N.switchedParents p)
    (univ.filter fun v ↦ (N.liveChildren p v).card ≠ 1)

/-- **Cluster containment.** For a finite rooted network on a finite taxon set and any subset
`B`, the answer to containment is positive exactly when `B` is nonempty and proper and one
binary-displaying switching has an unsuppressed vertex from which precisely the leaves of `B`
are reachable. The same switching witnesses the condition for *all* taxa, including those
outside `B`.

Sources: Lu, Zhang and Leong (2017), “Concepts and notation”, CLUSTER CONTAINMENT,
doi:10.1186/s12864-017-3500-5. -/
theorem mem_softClusters_iff {X V : Type*} [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V]
    (N : ClusterNetwork X V) (B : Finset X) :
    B ∈ N.softClusters ↔ B.Nonempty ∧ B ≠ univ ∧ ∃ p ∈ N.displayingSwitchings,
      ∃ v, (N.liveChildren p v).card ≠ 1 ∧ ∀ x, x ∈ B ↔
        Relation.ReflTransGen (fun a b ↦ a ∈ N.switchedParents p b) v (N.label x).val := by
  simp only [softClusters, mem_biUnion, properClusters, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, ⟨v, hv, rfl⟩, hne, hproper⟩
    exact ⟨hne, hproper, p, hp, v, hv, N.mem_taxaBelow _ v⟩
  · rintro ⟨hne, hproper, p, hp, v, hv, hB⟩
    exact ⟨p, hp, ⟨v, hv, Finset.ext fun x ↦ (N.mem_taxaBelow _ v x).trans (hB x).symm⟩,
      hne, hproper⟩

end ClusterNetwork

/-- The hard Robinson–Foulds distance between finite rooted networks on the same finite taxon
set is half the cardinality of the symmetric difference of their hard-cluster families.

Sources: Lu, Zhang and Leong (2017), “Background”, doi:10.1186/s12864-017-3500-5. -/
def hardRF {X V W : Type*} [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (N : ClusterNetwork X V) (M : ClusterNetwork X W) : ℚ :=
  ((N.hardClusters ∆ M.hardClusters).card : ℚ) / 2

/-- The soft Robinson–Foulds distance between finite rooted networks on the same finite taxon
set is half the cardinality of the symmetric difference of their soft-cluster families.

Sources: Lu, Zhang and Leong (2017), “Concepts and notation”, doi:10.1186/s12864-017-3500-5. -/
def softRF {X V W : Type*} [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (N : ClusterNetwork X V) (M : ClusterNetwork X W) : ℚ :=
  ((N.softClusters ∆ M.softClusters).card : ℚ) / 2

/-- For finite rooted networks on the same finite taxa, the soft Robinson–Foulds distance is
half the number of subsets for which exactly one network answers yes to cluster containment.
The empty and full subsets do not contribute, since neither network contains them as clusters.

Sources: Lu, Zhang and Leong (2017), “The SRF distance algorithm”, doi:10.1186/s12864-017-3500-5. -/
theorem softRF_eq_half_disagreements {X V W : Type*} [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (N : ClusterNetwork X V) (M : ClusterNetwork X W) :
    softRF N M = ((univ.filter fun B : Finset X ↦
      ¬ (B ∈ N.softClusters ↔ B ∈ M.softClusters)).card : ℚ) / 2 := by
  have he : N.softClusters ∆ M.softClusters = univ.filter
      (fun B : Finset X ↦ ¬ (B ∈ N.softClusters ↔ B ∈ M.softClusters)) := by
    ext B
    simp only [mem_symmDiff, mem_filter, mem_univ, true_and]
    by_cases h : B ∈ N.softClusters <;> simp [h]
  rw [softRF, he]

/-- For two finite rooted networks on the same finite taxa, soft RF distance is nonnegative.

Sources: Derived here from Lu, Zhang and Leong (2017), “Concepts and notation”,
doi:10.1186/s12864-017-3500-5. -/
theorem softRF_nonneg {X V W : Type*} [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (N : ClusterNetwork X V) (M : ClusterNetwork X W) : 0 ≤ softRF N M := by
  unfold softRF
  positivity

/-- The soft RF distance from any finite rooted network on finite taxa to itself is zero.

Sources: Derived here from Lu, Zhang and Leong (2017), “Concepts and notation”,
doi:10.1186/s12864-017-3500-5. -/
@[simp] theorem softRF_self {X V : Type*} [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V]
    (N : ClusterNetwork X V) : softRF N N = 0 := by simp [softRF]

/-- Soft RF distance is symmetric for finite rooted networks on the same finite taxon set.

Sources: Derived here from Lu, Zhang and Leong (2017), “Concepts and notation”,
doi:10.1186/s12864-017-3500-5. -/
theorem softRF_comm {X V W : Type*} [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (N : ClusterNetwork X V) (M : ClusterNetwork X W) :
    softRF N M = softRF M N := by
  rw [softRF, softRF, symmDiff_comm]

/-- For any three finite rooted networks on the same finite taxon set, soft RF distance
satisfies the triangle inequality, even if their vertex sets differ.

Sources: Derived here from Lu, Zhang and Leong (2017), “Concepts and notation”,
doi:10.1186/s12864-017-3500-5. -/
theorem softRF_triangle {X V W U : Type*} [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (N : ClusterNetwork X V) (M : ClusterNetwork X W)
    (K : ClusterNetwork X U) : softRF N K ≤ softRF N M + softRF M K := by
  have h := (Finset.card_le_card
    (symmDiff_triangle N.softClusters M.softClusters K.softClusters)).trans (card_union_le _ _)
  unfold softRF
  rw [← add_div, div_le_div_iff_of_pos_right (by decide : (0 : ℚ) < 2)]
  exact_mod_cast h

/-- Two finite rooted networks on the same finite taxa have soft RF distance zero if and only
if they have exactly the same soft clusters. Thus the distance separates soft-cluster profiles;
it need not separate networks.

Sources: Lu, Zhang and Leong (2017), “Concepts and notation”, doi:10.1186/s12864-017-3500-5. -/
@[simp] theorem softRF_eq_zero_iff {X V W : Type*} [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (N : ClusterNetwork X V) (M : ClusterNetwork X W) :
    softRF N M = 0 ↔ N.softClusters = M.softClusters := by
  simp [softRF]

end Domains.Biology.Phylogenetics.SoftRobinsonFoulds
