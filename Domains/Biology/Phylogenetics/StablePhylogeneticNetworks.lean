/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.PendantUnfolding
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card

/-!
# Fold-up and stability of phylogenetic networks

A representation separates the vertices that survive suppression in the path tree (the root,
tree vertices and leaves) from the reticulations on the arcs between them. Each reticulation
has a unique downstream tree vertex `t`: follow its unique outgoing arc until reaching `t`.
If at least two reduced arcs enter `t`, its sole parent is a reticulation, called its *terminal*
reticulation here. All other reticulations with this endpoint feed another reticulation. They
are stored in `stack t`. This also represents non-compressed networks, with arbitrarily many
levels of reticulation above a tree vertex.

For semi-resolved inputs, the vertices of the folded skeleton are the distinct pendant shapes. Its
outgoing arcs of a shape are its children, with multiplicity, and a multiply entered shape has one
terminal reticulation above it. Equivalently, subdivide incoming arcs before identifying equal
pendant trees: a subdivision vertex with only one remaining incoming arc is suppressed, while a
multiply entered one survives. The construction allows parallel arcs in the fold-up. For the
identification of tree vertices with equivalence classes of pendant trees in the sound case,
see also Huber and Scholz, *Phylogenetic networks that are their own fold-ups*, Lemma 3.1,
https://arxiv.org/abs/1804.01841.

References: K. T. Huber, V. Moulton, M. Steel and T. Wu, *Folding and unfolding phylogenetic
trees and networks* (2016), §§2–4, https://doi.org/10.1007/s00285-016-0993-5.
-/

@[expose] public section

namespace StablePhylogenetics

open DAGUnfolding

universe u v

/-- The number of reduced arcs from `u` to `t` in a finitely branching labelled DAG.
Sources: Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
noncomputable def multiplicity {V X : Type*} (B : Branching V X) (u t : V) : ℕ := by
  classical exact (B.next u).count t

/-- A routed presentation with taxon labels in `X` and tree vertices (including the root) in `V`.
The multiset `dag.next u` counts the arcs out of `u` by their first downstream tree vertex `t`.
The `i`th such arc enters `entry u t i`: `some h` is a stacked reticulation, `none` is the
terminal reticulation above `t` if several arcs end at `t`, and otherwise is `t` itself.
`down t h` is the unique child of a stacked reticulation, either another stacked reticulation
or the terminal reticulation. `IsPhylogenetic` imposes the network and taxon conditions.
Sources: Huber et al. (2016), §§2–4, https://doi.org/10.1007/s00285-016-0993-5;
encoding by downstream tree vertices derived here. -/
structure Network (V : Type u) (X : Type v) where
  /-- Root and tree vertices with the suppressed arc destinations and optional taxon labels.
Sources: Huber et al. (2016), §§2–4, https://doi.org/10.1007/s00285-016-0993-5. -/
  dag : Branching V (Option X)
  /-- Distinguished root.
Sources: Huber et al. (2016), §§2–4, https://doi.org/10.1007/s00285-016-0993-5. -/
  root : V
  /-- Reticulations above `t` whose child is another reticulation.
Sources: Huber et al. (2016), §§2–4, https://doi.org/10.1007/s00285-016-0993-5. -/
  stack : V → Type u
  /-- The next reticulation down, `none` for the terminal reticulation above `t`.
Sources: Huber et al. (2016), §§2–4, https://doi.org/10.1007/s00285-016-0993-5. -/
  down : (t : V) → stack t → Option (stack t)
  /-- Actual child selected by each distinct outgoing arc to the downstream tree vertex `t`.
Sources: Huber et al. (2016), §§2–4, https://doi.org/10.1007/s00285-016-0993-5. -/
  entry : (u t : V) → Fin (multiplicity dag u t) → Option (stack t)

namespace Network

/-- Every vertex of the reduced graph `dag` is reachable from `root` by zero or more arcs.
For `IsPhylogenetic` presentations, in which the intervening reticulation chains terminate, this
also expresses reachability of the tree vertices of the expanded network.
Sources: Huber et al. (2016), §§2–3, https://doi.org/10.1007/s00285-016-0993-5. -/
def Rooted {V X : Type*} (N : Network V X)
    : Prop := ∀ v, Relation.ReflTransGen (fun a b => b ∈ N.dag.next a) N.root v

/-- Incoming arcs of the specified entry point above `t`: an arc out of a tree vertex, or the
single outgoing arc of a stacked reticulation routed there. The terminal entry point is `none`.
Sources: Derived from the arc incidences of Huber et al. (2016), §2,
https://doi.org/10.1007/s00285-016-0993-5. -/
abbrev Incoming {V X : Type*} (N : Network V X) (t : V) (z : Option (N.stack t)) :=
  (Σ u, {i : Fin (multiplicity N.dag u t) // N.entry u t i = z}) ⊕
    {h : N.stack t // N.down t h = z}

/-- A network is simple when no two arcs from one tree vertex enter the same immediate child.
Reticulations have only one outgoing arc, so they cannot be sources of parallel arcs.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
def Simple {V X : Type*} (N : Network V X) : Prop := ∀ u t, Function.Injective (N.entry u t)

/-- In a finite routed X-network the root reaches all tree vertices, has no incoming arcs and has
at least two children. Other tree vertices have zero or at least two outgoing arcs. Labels give a
bijection from leaves to `X`, which has at least two elements. Parallel arcs are allowed.
Reticulation stacks are finite, terminate at their terminal reticulation, and all reticulations
have at least two incoming arcs. Without a stack a terminal reticulation is inserted exactly
when at least two arcs reach that endpoint, so its degree bound holds by construction.
Sources: Huber et al. (2016), §2, definition of an X-network,
https://doi.org/10.1007/s00285-016-0993-5. -/
structure IsXNetwork {V X : Type*} (N : Network V X) : Prop where
  /-- The set of tree vertices, including the root, is finite.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  finiteTree : Finite V
  /-- Every tree vertex is reachable from the root.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  rooted : N.Rooted
  /-- No arc enters the root.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  rootSource : ∀ u, N.root ∉ N.dag.next u
  /-- The root has at least two outgoing arcs.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  rootFork : 2 ≤ (N.dag.next N.root).card
  /-- No tree vertex has exactly one outgoing arc.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  noUnary : ∀ v, (N.dag.next v).card ≠ 1
  /-- The unlabelled vertices are exactly the vertices with children.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  interior : ∀ v, N.dag.label v = none ↔ N.dag.next v ≠ 0
  /-- Each taxon labels exactly one tree vertex.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  taxa : ∀ x, ∃! v, N.dag.label v = some x
  /-- There are at least two distinct taxa.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  twoTaxa : Nontrivial X
  /-- Only finitely many stacked reticulations feed each tree vertex.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  finiteStack : ∀ t, Finite (N.stack t)
  /-- Following the unique child of a stacked reticulation terminates.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  terminates : ∀ t, WellFounded (fun b a : N.stack t => N.down t a = some b)
  /-- Every stacked reticulation has at least two incoming arcs.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  branchingStack : ∀ t (h : N.stack t), Nontrivial (N.Incoming t (some h))
  /-- If a stack exists above `t`, its terminal reticulation has at least two incoming arcs.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  branchingTerminal : ∀ t, Nonempty (N.stack t) → Nontrivial (N.Incoming t none)

/-- A phylogenetic network is an X-network without parallel arcs. Its other degree, labelling,
reachability and finiteness requirements are exactly those of `IsXNetwork`.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
structure IsPhylogenetic {V X : Type*} (N : Network V X) : Prop extends N.IsXNetwork where
  /-- No outgoing pair of arcs has identical endpoints.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  simple : N.Simple

/-- Every non-root tree vertex with positive out-degree has exactly two outgoing arcs, counted
with multiplicity. This degree condition makes sense on an X-network even with parallel arcs.
Sources: Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
def HasSemiResolvedDegrees {V X : Type*} (N : Network V X) : Prop :=
  ∀ v, v ≠ N.root → N.dag.next v ≠ 0 → (N.dag.next v).card = 2

/-- A semi-resolved phylogenetic network satisfies all `IsPhylogenetic` conditions and its
non-root tree vertices that are not leaves have exactly two outgoing arcs.
Sources: Huber et al. (2016), §3 and Theorem 1, https://doi.org/10.1007/s00285-016-0993-5. -/
structure SemiResolved {V X : Type*} (N : Network V X) : Prop extends N.IsPhylogenetic where
  /-- Non-root, non-leaf tree vertices have precisely two outgoing arcs.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  binaryFork : N.HasSemiResolvedDegrees

/-- A network is compressed when no reticulation has another reticulation as its child:
precisely the nonterminal (stacked) reticulations are absent.
Sources: Huber et al. (2016), §4, https://doi.org/10.1007/s00285-016-0993-5. -/
def Compressed {V X : Type*} (N : Network V X) : Prop := ∀ t, IsEmpty (N.stack t)

/-- The unordered tree of paths in the reduced graph `dag` starting at `root`. It inherits each
endpoint's label and follows each arc with its multiplicity. For `IsPhylogenetic` presentations
its expanded-network interpretation suppresses the terminating unary reticulation chains.
Sources: Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
noncomputable def unfolding {V X : Type*} (N : Network V X)
    : Shape (Option X) := N.dag.unfold N.root

/-- A rooted network is irreducible when two non-root tree vertices with isomorphic pendant
unfoldings must coincide. At any path to a tree vertex `v` the remaining path tree depends only
on the endpoint, so is `dag.unfold v`; equality compares unordered trees with labels.
Sources: Huber et al. (2016), §4, identifiable pairs, https://doi.org/10.1007/s00285-016-0993-5. -/
def Irreducible {V X : Type*} (N : Network V X) : Prop := ∀ v w, v ≠ N.root → w ≠ N.root →
  (N.dag.unfold v).Isomorphic (N.dag.unfold w) → v = w

/-- Vertices `v,w` have the same set of immediate children if they enter exactly the same
ports, distinguished by downstream tree vertex and actual first reticulation (if any).
This compares actual child vertices, not the labels or unfolded shapes of their descendants.
Sources: Huber et al. (2016), Theorem 1(iii), https://doi.org/10.1007/s00285-016-0993-5. -/
def SameChildren {V X : Type*} (N : Network V X) (v w : V) : Prop := ∀ t z,
  (∃ i, N.entry v t i = z) ↔ ∃ j, N.entry w t j = z

/-- A routed endpoint `t` has a terminal reticulation immediately above it if it has stacked
reticulations above it, or if at least two reduced arcs enter `t` (two different sources, or
two arcs from one source). In a phylogenetic presentation the stack case also forces multiple
incoming reduced arcs. The terminal reticulation has the single child `t`.
Sources: Huber et al. (2016), §§2–4, https://doi.org/10.1007/s00285-016-0993-5. -/
def HasTerminal {V X : Type*} (N : Network V X) (t : V) : Prop :=
  Nonempty (N.stack t) ∨ (∃ u w, u ≠ w ∧ t ∈ N.dag.next u ∧ t ∈ N.dag.next w) ∨
  ∃ u, ({t, t} : Multiset V) ≤ N.dag.next u

/-- The expanded vertex set: the root and tree vertices, the terminal reticulations (one per
multiply entered endpoint), and all stacked reticulations. The two reticulation summands are
disjoint, including when they have the same downstream endpoint.
Sources: Huber et al. (2016), §§2–4, https://doi.org/10.1007/s00285-016-0993-5. -/
abbrev Vertex {V X : Type*} (N : Network V X) :=
  V ⊕ ({t // N.HasTerminal t} ⊕ (Σ t, N.stack t))

/-- Decode an entry port into an ordinary vertex. A stacked port is that reticulation itself.
The final port is the terminal reticulation where one exists, and the tree endpoint otherwise.
Sources: Derived here from Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
noncomputable def portVertex {V X : Type*} (N : Network V X) : (Σ t, Option (N.stack t)) → N.Vertex
  | ⟨t, some h⟩ => .inr (.inr ⟨t, h⟩)
  | ⟨t, none⟩ => by classical exact if ht : N.HasTerminal t then .inr (.inl ⟨t, ht⟩) else .inl t

private theorem port_injective {V X : Type*} (N : Network V X) :
    Function.Injective N.portVertex := by
  let view : N.Vertex → Σ t, Option (N.stack t)
    | .inl t => ⟨t, none⟩
    | .inr (.inl t) => ⟨t.val, none⟩
    | .inr (.inr h) => ⟨h.1, some h.2⟩
  apply Function.LeftInverse.injective (g := view)
  rintro ⟨t, _ | h⟩
  · classical
    by_cases ht : N.HasTerminal t <;> simp [portVertex, ht, view]
  · rfl

/-- Ordinary parent-to-child adjacency of the expanded network. Arcs leaving a tree vertex
enter their indicated port; a terminal reticulation feeds its tree vertex; a stacked
reticulation feeds its next port. The relation forgets only parallel-arc multiplicity.
Sources: Huber et al. (2016), §§2–4, https://doi.org/10.1007/s00285-016-0993-5. -/
def Adj {V X : Type*} (N : Network V X) : N.Vertex → N.Vertex → Prop
  | .inl u, b => ∃ t i, N.portVertex ⟨t, N.entry u t i⟩ = b
  | .inr (.inl t), b => b = .inl t.val
  | .inr (.inr h), b => b = N.portVertex ⟨h.1, N.down h.1 h.2⟩

/-- In a routed network the expanded graph has an arc from tree vertex `u` to the vertex of
port `(t,z)` exactly when one of the reduced arc occurrences from `u` to `t` enters `z`.
Sources: Derived from Huber et al. (2016), §§2–3, https://doi.org/10.1007/s00285-016-0993-5. -/
theorem adj_port_iff {V X : Type*} (N : Network V X) (u t : V) (z : Option (N.stack t)) :
    N.Adj (.inl u) (N.portVertex ⟨t, z⟩) ↔ ∃ i, N.entry u t i = z := by
  constructor
  · rintro ⟨a, i, hi⟩
    have p := N.port_injective hi
    cases p
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨t, i, rfl⟩

/-- In any routed presentation, two tree vertices have the same child sets exactly when their
ordinary outgoing adjacency predicates agree on every expanded vertex, reticulations included.
Sources: Huber et al. (2016), Theorem 1(iii), https://doi.org/10.1007/s00285-016-0993-5. -/
theorem sameChildren_iff_adj {V X : Type*} (N : Network V X) (v w : V) : N.SameChildren v w ↔
    ∀ b, N.Adj (.inl v) b ↔ N.Adj (.inl w) b := by
  constructor
  · intro h b
    constructor
    · rintro ⟨t, i, rfl⟩
      exact (N.adj_port_iff ..).2 ((h t _).1 ⟨i, rfl⟩)
    · rintro ⟨t, i, rfl⟩
      exact (N.adj_port_iff ..).2 ((h t _).2 ⟨i, rfl⟩)
  · exact fun h t z => (N.adj_port_iff v t z).symm.trans ((h _).trans (N.adj_port_iff w t z))

/-- A routed presentation is compressed exactly when its expanded graph contains no arc from a
reticulation to a reticulation. This statement uses ordinary one-arc adjacency without suppressing
any vertices.
Sources: Huber et al. (2016), §4, compression, https://doi.org/10.1007/s00285-016-0993-5. -/
theorem compressed_iff_no_reticulation_arc {V X : Type*} (N : Network V X) : N.Compressed ↔
    ∀ h k, ¬N.Adj (.inr h) (.inr k) := by
  constructor
  · rintro hc (t | ⟨t, h⟩) k
    · simp [Adj]
    · exact ((hc t).false h).elim
  · intro hh t
    refine ⟨fun h => ?_⟩
    cases he : N.down t h with
    | none =>
      have ht : N.HasTerminal t := Or.inl ⟨h⟩
      apply hh (.inr ⟨t, h⟩) (.inl ⟨t, ht⟩)
      simp [Adj, he, portVertex, ht]
    | some k =>
      apply hh (.inr ⟨t, h⟩) (.inr ⟨t, k⟩)
      simp [Adj, he, portVertex]

/-- Distinct non-leaf, non-root tree vertices cannot have the same set of immediate children.
The non-leaf restriction matters: all leaves have empty child set.
Sources: Huber et al. (2016), Theorem 1(iii) and its proof (ii) ⇒ (iii),
https://doi.org/10.1007/s00285-016-0993-5; non-leaf restriction made explicit. -/
def Separated {V X : Type*} (N : Network V X)
    : Prop := ∀ v w, v ≠ N.root → w ≠ N.root → N.dag.label v = none →
  N.dag.label w = none → N.SameChildren v w → v = w

/-- Two presentations are isomorphic if bijections of tree vertices and of each reticulation
stack preserve the root, taxon labels, reduced arc multisets, stack exits and multiplicities of
arcs into each stacked reticulation. Arcs into the terminal port are determined by subtraction
from the total multiplicity to its endpoint. The vertex bijections therefore need not order arcs.
Sources: Huber et al. (2016), §2, label- and multiplicity-preserving network isomorphism,
https://doi.org/10.1007/s00285-016-0993-5. -/
def Isomorphic {V W X : Type*} (N : Network V X) (M : Network W X) : Prop :=
  ∃ (e : V ≃ W) (g : ∀ t, N.stack t ≃ M.stack (e t)), e N.root = M.root ∧
    (∀ t, N.dag.label t = M.dag.label (e t)) ∧
    (∀ t, (N.dag.next t).map e = M.dag.next (e t)) ∧
    (∀ t h, (N.down t h).map (g t) = M.down (e t) (g t h)) ∧
    ∀ u t h, Nat.card {i // N.entry u t i = some h} =
      Nat.card {j // M.entry (e u) (e t) j = some (g t h)}

/-- The stack-free routing of any well-founded, finitely branching labelled skeleton rooted at
`r`: each multiply entered vertex gets one reticulation with precisely those incoming arcs.
No uniqueness of labels, simplicity, or binary branching is assumed in this construction.
Sources: Huber et al. (2016), §3, subdivision and identification of incoming arcs,
https://doi.org/10.1007/s00285-016-0993-5. -/
def flat {V X : Type*} (B : Branching V (Option X)) (r : V) : Network V X where
  dag := B
  root := r
  stack _ := PEmpty
  down _ := PEmpty.elim
  entry _ _ _ := none

end Network

/-- A semi-resolved MUL-tree in its unordered canonical representation. Its root branches at
least twice; every other internal vertex has exactly two children; all and only leaves carry
labels, and every taxon occurs, possibly more than once. The taxon type has at least two values.
Canonicalization discards sibling order but not multiplicity (`Shape.isomorphic_iff_normalize_eq`).
Sources: Huber et al. (2016), §§2–4, https://doi.org/10.1007/s00285-016-0993-5. -/
structure ResolvedMUL (X : Type*) where
  /-- The unordered tree, including the labels and all occurrences of its children.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  tree : Shape (Option X)
  /-- All child orders represent their unordered normalization.
Sources: Derived here from Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  canonical : tree.normalize = tree
  /-- The root has at least two children.
Sources: Huber et al. (2016), §§2–3, https://doi.org/10.1007/s00285-016-0993-5. -/
  rootFork : 2 ≤ tree.children.card
  /-- Each non-root, non-leaf vertex has two children.
Sources: Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
  binaryBelow : ∀ s, tree.Below s → s ≠ tree → s.children ≠ 0 → s.children.card = 2
  /-- Interior vertices are precisely the unlabelled vertices.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  interior : ∀ s, tree.Below s → (s.rootLabel = none ↔ s.children ≠ 0)
  /-- Every taxon occurs as a leaf label.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  covers : ∀ x, ∃ s, tree.Below s ∧ s.rootLabel = some x
  /-- The label set has at least two elements.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  twoTaxa : Nontrivial X

/-- A binary MUL-tree is a semi-resolved MUL-tree whose root also has exactly two children.
Sources: Huber et al. (2016), §3, Proposition 1, https://doi.org/10.1007/s00285-016-0993-5. -/
structure BinaryMUL (X : Type*) extends ResolvedMUL X where
  /-- The root is bifurcating, as are all the other internal vertices.
Sources: Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
  rootBinary : tree.children.card = 2

private theorem unfold_label {V X : Type*} (N : Network V X) (v : V) :
    (N.dag.unfold v).rootLabel = N.dag.label v := by rw [N.dag.unfold_eq]; rfl

/-- The unfolding of a semi-resolved phylogenetic network as a semi-resolved MUL-tree. Each path
ending at `v` inherits the label and out-degree of `v`; repeated labels are allowed. The root
has at least two children and all other non-leaf tree vertices have exactly two.
Sources: Huber et al. (2016), §§2–4, https://doi.org/10.1007/s00285-016-0993-5. -/
noncomputable def Network.resolvedUnfolding {V X : Type*} (N : Network V X) (h : N.SemiResolved) :
    ResolvedMUL X where
  tree := N.unfolding
  canonical := N.dag.normalize_unfold N.root
  rootFork := by simpa only [unfolding, N.dag.children_unfold, Multiset.card_map] using h.rootFork
  binaryBelow := by
    intro s hs hn hc
    obtain ⟨v, _, rfl⟩ := (N.dag.below_unfold_iff _ _).1 hs
    rw [N.dag.children_unfold, Multiset.card_map]
    apply h.binaryFork v (fun hv => hn (congrArg N.dag.unfold hv))
    simpa only [N.dag.children_unfold, ne_eq, Multiset.map_eq_zero] using hc
  interior := by
    intro s hs
    obtain ⟨v, _, rfl⟩ := (N.dag.below_unfold_iff _ _).1 hs
    simpa only [unfold_label, N.dag.children_unfold, ne_eq, Multiset.map_eq_zero] using h.interior v
  covers := by
    intro x
    obtain ⟨v, hv, _⟩ := h.taxa x
    exact ⟨_, (N.dag.below_unfold_iff _ _).2 ⟨v, h.rooted v, rfl⟩, (unfold_label N v).trans hv⟩
  twoTaxa := h.twoTaxa

/-- The fold-up of a semi-resolved MUL-tree on at least two taxa. Tree vertices are the distinct
pendant shapes. Each shape retains one outgoing arc per child occurrence, and a multiply entered
shape receives a terminal reticulation. Parallel arcs are retained. The input type excludes
multifurcating non-root vertices; no general non-binary folding algorithm is asserted.
Sources: Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
noncomputable def fold {X : Type*} (T : ResolvedMUL X) : Network {s // T.tree.Below s} X :=
  Network.flat T.tree.foldedBranching ⟨T.tree, .refl⟩

/-- For a semi-resolved MUL-tree (root out-degree at least two, other internal vertices of
out-degree two, leaves labelled surjectively by at least two taxa), unfolding its fold-up recovers
the original unordered labelled tree. Parallel arcs in the fold count separately; neither
simplicity of the fold nor a general non-binary fold-up is assumed.
Sources: Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
theorem unfolding_fold {X : Type*} (T : ResolvedMUL X) : (fold T).unfolding = T.tree :=
  (T.tree.unfold_foldedBranching ⟨T.tree, .refl⟩).trans T.canonical

namespace Network

/-- A semi-resolved phylogenetic network is stable when it is isomorphic, preserving root,
labels and arc multiplicities, to the fold-up of its own unordered unfolding.
Sources: Huber et al. (2016), §4, https://doi.org/10.1007/s00285-016-0993-5. -/
def Stable {V X : Type*} (N : Network V X) (h : N.SemiResolved) : Prop :=
  N.Isomorphic (fold (N.resolvedUnfolding h))

private noncomputable def project {V X : Type*} (N : Network V X)
    (hr : N.Rooted) (v : V) : {s // N.unfolding.Below s} :=
  ⟨N.dag.unfold v, (N.dag.below_unfold_iff _ _).2 ⟨v, hr v, rfl⟩⟩

private theorem project_onto {V X : Type*} (N : Network V X)
    (hr : N.Rooted) : Function.Surjective (N.project hr) := by
  rintro ⟨s, hs⟩
  obtain ⟨v, _, hv⟩ := (N.dag.below_unfold_iff _ _).1 hs
  exact ⟨v, Subtype.ext hv⟩

private theorem inj_iff_irreducible {V X : Type*} (N : Network V X)
    (hr : N.Rooted) : Function.Injective N.dag.unfold ↔
    N.Irreducible := by
  constructor
  · intro h v w _ _ he
    apply h
    simpa only [Branching.normalize_unfold] using (Shape.isomorphic_iff_normalize_eq ..).1 he
  · intro h v w he
    by_cases hv : v = N.root
    · subst v
      exact N.dag.eq_of_reachable_unfold_eq (hr w) he
    by_cases hw : w = N.root
    · subst w
      exact (N.dag.eq_of_reachable_unfold_eq (hr v) he.symm).symm
    apply h v w hv hw
    apply (Shape.isomorphic_iff_normalize_eq ..).2
    simpa only [Branching.normalize_unfold] using he

/-- For a semi-resolved phylogenetic network, folding its unfolding recovers it up to
isomorphism exactly when it is compressed and irreducible. The projection maps each tree vertex
to its pendant shape. It is surjective by path lifting, and bijective exactly in the irreducible
case. No assertion about multifurcating non-root tree vertices is made.
Sources: Huber et al. (2016), Theorem 1(i)–(ii), https://doi.org/10.1007/s00285-016-0993-5. -/
theorem stable_iff_compressed_irreducible {V X : Type*} (N : Network V X) (h : N.SemiResolved) :
    N.Stable h ↔ N.Compressed ∧ N.Irreducible := by
  let _ := h.finiteTree
  have hr := h.rooted
  constructor
  · rintro ⟨e, g, _⟩
    refine ⟨fun t => ⟨fun h => PEmpty.elim (g t h)⟩, (N.inj_iff_irreducible hr).1 ?_⟩
    have hi := (Finite.injective_iff_surjective_of_equiv e).2 (N.project_onto hr)
    exact fun v w he => hi (Subtype.ext he)
  · rintro ⟨hc, hi⟩
    have inj := (N.inj_iff_irreducible hr).2 hi
    let e := Equiv.ofBijective (N.project hr) ⟨fun _ _ he => inj (congrArg Subtype.val he),
      N.project_onto hr⟩
    let g (t : V) : N.stack t ≃ PEmpty :=
      ⟨fun h => ((hc t).false h).elim, PEmpty.elim, fun h => ((hc t).false h).elim,
        by intro z; cases z⟩
    refine ⟨e, g, Subtype.ext rfl, ?_, ?_, ?_, ?_⟩
    · intro t
      change N.dag.label t = (N.dag.unfold t).rootLabel
      rw [N.dag.unfold_eq]; rfl
    · intro t
      apply Multiset.map_injective (f := Subtype.val) Subtype.val_injective
      change ((N.dag.next t).map e).map Subtype.val =
        (N.unfolding.subChildren (e t)).map Subtype.val
      rw [Shape.subChildren_val, Multiset.map_map]
      exact (N.dag.children_unfold t).symm
    · intro t h
      exact ((hc t).false h).elim
    · intro _ t h
      exact ((hc t).false h).elim

private theorem sameChildren_compressed {V X : Type*} (N : Network V X)
    (hc : N.Compressed) (v w : V) : N.SameChildren v w ↔
    ∀ t, t ∈ N.dag.next v ↔ t ∈ N.dag.next w := by
  classical
  have port (u t : V) (i : Fin (multiplicity N.dag u t)) : N.entry u t i = none := by
    cases e : N.entry u t i with
    | none => rfl
    | some h => exact ((hc t).false h).elim
  have hit (u t : V) : (∃ i, N.entry u t i = none) ↔ t ∈ N.dag.next u := by
    constructor
    · rintro ⟨i, _⟩
      exact Multiset.count_pos.mp (Nat.zero_lt_of_lt i.isLt)
    · intro h
      exact ⟨⟨0, Multiset.count_pos.mpr h⟩, port ..⟩
  constructor
  · exact fun h t => (hit v t).symm.trans ((h t none).trans (hit w t))
  · rintro h t (_ | k)
    · exact (hit v t).trans ((h t).trans (hit w t).symm)
    · exact ((hc t).false k).elim

private theorem nodup_compressed {V X : Type*} (N : Network V X)
    (h : N.IsPhylogenetic) (hc : N.Compressed) (u : V) :
    (N.dag.next u).Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro t
  by_contra! ht
  have hpos : 1 < multiplicity N.dag u t := ht
  let i : Fin (multiplicity N.dag u t) := ⟨0, by omega⟩
  let j : Fin (multiplicity N.dag u t) := ⟨1, hpos⟩
  have eq_none (k : Fin (multiplicity N.dag u t)) : N.entry u t k = none := by
    cases N.entry u t k with
    | none => rfl
    | some x => exact ((hc t).false x).elim
  have bad := congrArg Fin.val (h.simple u t ((eq_none i).trans (eq_none j).symm))
  exact Nat.zero_ne_one bad

private theorem separated_iff {V X : Type*} (N : Network V X)
    (h : N.IsPhylogenetic) (hc : N.Compressed) :
    N.Irreducible ↔ N.Separated := by
  classical
  constructor
  · intro hi v w hv hw lv lw twins
    apply hi v w hv hw
    apply (Shape.isomorphic_iff_normalize_eq ..).2
    simp only [Branching.normalize_unfold]
    apply (N.dag.unfold_eq_iff v w).2
    refine ⟨lv.trans lw.symm, congrArg (Multiset.map N.dag.unfold) ?_⟩
    exact (Multiset.Nodup.ext (N.nodup_compressed h hc v) (N.nodup_compressed h hc w)).2
      ((N.sameChildren_compressed hc v w).1 twins)
  · intro sep
    apply (N.inj_iff_irreducible h.rooted).1
    apply N.dag.unfold_injective_of_local
    intro v w he hs
    have lab := ((N.dag.unfold_eq_iff v w).1 he).1
    by_cases vr : v = N.root
    · subst v
      exact N.dag.eq_of_reachable_unfold_eq (h.rooted w) he
    by_cases wr : w = N.root
    · subst w
      exact (N.dag.eq_of_reachable_unfold_eq (h.rooted v) he.symm).symm
    cases lv : N.dag.label v with
    | some x => exact ((h.taxa x).unique lv (lab.symm.trans lv))
    | none => exact sep v w vr wr lv (lab.symm.trans lv) ((N.sameChildren_compressed hc v w).2 hs)

/-- For a semi-resolved phylogenetic network on at least two taxa the following are equivalent:
(i) fold-up of the unfolding is isomorphic to the network; (ii) the network is compressed and
irreducible; (iii) the network is compressed and no two distinct non-leaf tree vertices have
the same child set. The root is not a tree vertex in this convention. The network is a finite,
rooted, simple DAG, leaves have distinct taxon labels, tree vertices have in-degree one,
non-leaf tree vertices have out-degree two, and reticulations have in-degree at least two and
out-degree one. The root has out-degree at least two.
Sources: Huber, Moulton, Steel and Wu, *Folding and unfolding phylogenetic trees and networks*
(2016), Theorem 1, https://doi.org/10.1007/s00285-016-0993-5. Clause (iii) makes the non-leaf
qualification used by the published proof explicit. -/
theorem stable_characterization {V X : Type*} (N : Network V X) (h : N.SemiResolved) :
    (N.Stable h ↔ N.Compressed ∧ N.Irreducible) ∧ (N.Stable h ↔ N.Compressed ∧ N.Separated) := by
  have first := N.stable_iff_compressed_irreducible h
  exact ⟨first, first.trans ⟨fun ⟨c, i⟩ => ⟨c, (N.separated_iff h.toIsPhylogenetic c).1 i⟩,
    fun ⟨c, s⟩ => ⟨c, (N.separated_iff h.toIsPhylogenetic c).2 s⟩⟩⟩

end Network

/-- The two-leaf phylogenetic tree: the root `0` has children `1,2` labelled `0,1`, respectively;
there are no other arcs or reticulations.
Sources: Derived here to test Huber et al. (2016), Theorem 1(iii),
https://doi.org/10.1007/s00285-016-0993-5. -/
def twoLeafTree : Network (Fin 3) (Fin 2) :=
  Network.flat {
    label := ![none, some 0, some 1]
    next := ![{1, 2}, 0, 0]
    wf := by
      apply Subrelation.wf _ (measure (fun i : Fin 3 => 3 - i.val)).wf
      intro a b
      exact (by decide : ∀ a b : Fin 3, a ∈ (![{1, 2}, 0, 0] b : Multiset (Fin 3)) →
        3 - a.val < 3 - b.val) a b } 0

private theorem rooted_of_numbering {n : ℕ} {X : Type*} (N : Network (Fin n) X)
    (pred : ∀ v, v ≠ N.root → ∃ u : Fin n, u.val < v.val ∧ v ∈ N.dag.next u) : N.Rooted := by
  intro v
  induction v using (measure (fun v : Fin n => v.val)).wf.induction with
  | h v ih =>
    by_cases e : v = N.root
    · subst v; exact .refl
    obtain ⟨u, hu, he⟩ := pred v e
    exact (ih u hu).tail he

private theorem simple_of_rows {V X : Type*} (N : Network V X) (nd : ∀ u, (N.dag.next u).Nodup) :
    N.Simple := by
  classical
  intro u t i j _
  apply Fin.ext
  have hn : multiplicity N.dag u t ≤ 1 := Multiset.nodup_iff_count_le_one.mp (nd u) t
  have hi := i.isLt
  have hj := j.isLt
  omega

private theorem flat_xNetwork {V X : Type*} [Finite V] [Nontrivial X]
    (B : Branching V (Option X)) (r : V) (hr : (Network.flat B r).Rooted)
    (src : ∀ u, r ∉ B.next u) (fork : 2 ≤ (B.next r).card) (arity : ∀ v, (B.next v).card ≠ 1)
    (lab : ∀ v, B.label v = none ↔ B.next v ≠ 0) (bij : ∀ x, ∃! v, B.label v = some x) :
    (Network.flat B r).IsXNetwork := by
  refine ⟨inferInstance, hr, src, fork, arity, lab, bij, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro _; exact inferInstanceAs (Finite PEmpty)
  · intro _; exact ⟨fun z => nomatch z⟩
  · intro _ z; exact nomatch z
  · rintro _ ⟨z⟩; exact nomatch z

/-- A finite rooted labelled skeleton, without multiple arcs, gives a phylogenetic network by
flat routing if the root has in-degree zero and out-degree at least two, there are no unary tree
vertices, and labels are a bijection from the leaves to a set of at least two taxa.
Sources: Derived from Huber et al. (2016), §§2–3, https://doi.org/10.1007/s00285-016-0993-5. -/
theorem Network.flat_phylogenetic {V X : Type*} [Finite V] [Nontrivial X]
    (B : Branching V (Option X)) (r : V) (hr : (Network.flat B r).Rooted)
    (src : ∀ u, r ∉ B.next u) (fork : 2 ≤ (B.next r).card) (arity : ∀ v, (B.next v).card ≠ 1)
    (lab : ∀ v, B.label v = none ↔ B.next v ≠ 0) (bij : ∀ x, ∃! v, B.label v = some x)
    (simplicity : ∀ v, (B.next v).Nodup) : (Network.flat B r).IsPhylogenetic :=
  ⟨flat_xNetwork B r hr src fork arity lab bij, simple_of_rows _ simplicity⟩

/-- No pair of distinct siblings in the semi-resolved MUL-tree roots isomorphic pendant trees.
At each parent the child occurrences are counted, then mapped to their unordered subtree shapes:
`Nodup` forbids two occurrences with the same shape, not merely two different child values.
Sources: Huber et al. (2016), Proposition 1, https://doi.org/10.1007/s00285-016-0993-5. -/
def ResolvedMUL.NoIsomorphicSiblings {X : Type*} (T : ResolvedMUL X) : Prop :=
  ∀ s, T.tree.Below s → (s.children.map Shape.normalize).Nodup

private theorem canonical_below {X : Type*} (T : ResolvedMUL X) {s} (hs : T.tree.Below s) :
    s.normalize = s := by
  have h : T.tree.normalize.Below s := T.canonical.symm ▸ hs
  obtain ⟨a, _, rfl⟩ := ((Shape.rawTrees _).below_unfold_iff _ _).1 h
  exact (Shape.rawTrees _).normalize_unfold a

private theorem normalize_children_of_below {X : Type*} (T : ResolvedMUL X) {s}
    (hs : T.tree.Below s) : s.children.map Shape.normalize = s.children := by
  calc
    _ = s.children.map (fun x => x) :=
      Multiset.map_congr rfl fun _ h => canonical_below T (hs.tail h)
    _ = _ := Multiset.map_id' _

/-- Folding any semi-resolved MUL-tree on at least two taxa produces an X-network with
semi-resolved degrees, whether or not siblings have isomorphic subtrees. In particular a binary
MUL-tree can fold to a multigraph of the right degrees with parallel arcs.
Sources: Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
theorem fold_isXNetwork_and_degrees {X : Type*} (T : ResolvedMUL X) :
    (fold T).IsXNetwork ∧ (fold T).HasSemiResolvedDegrees := by
  let F := fold T
  let _ : Finite {s // T.tree.Below s} := T.tree.finite_below.to_subtype
  let _ : Nontrivial X := T.twoTaxa
  have val (p : {s // T.tree.Below s}) : (F.dag.next p).map Subtype.val = p.val.children :=
    T.tree.subChildren_val p
  have card (p) : (F.dag.next p).card = p.val.children.card := by
    simpa only [Multiset.card_map] using congrArg Multiset.card (val p)
  have zero (p) : F.dag.next p = 0 ↔ p.val.children = 0 := by rw [← val p, Multiset.map_eq_zero]
  have deg : F.HasSemiResolvedDegrees := by
    intro p hp hn
    exact (card p).trans (T.binaryBelow _ p.property (fun e => hp (Subtype.ext e))
      (fun e => hn ((zero p).2 e)))
  refine ⟨flat_xNetwork T.tree.foldedBranching ⟨T.tree, .refl⟩ T.tree.rooted_foldedBranching.1
    T.tree.rooted_foldedBranching.2 ((card _).symm ▸ T.rootFork) ?_ ?_ ?_, deg⟩
  · intro p
    by_cases he : p = F.root
    · subst p
      rw [show (T.tree.foldedBranching.next F.root).card = T.tree.children.card from card _]
      have hr := T.rootFork; omega
    by_cases hn : F.dag.next p = 0
    · change (F.dag.next p).card ≠ 1; simp [hn]
    · change (F.dag.next p).card ≠ 1; rw [deg p he hn]; decide
  · intro p
    exact (T.interior p.val p.property).trans (not_congr (zero p).symm)
  · intro x
    have leaf (p : {s // T.tree.Below s}) (h : p.val.rootLabel = some x) :
        p.val = unorderedNode (some x) 0 := by
      have empty : p.val.children = 0 := by
        by_contra hn
        exact (Option.some_ne_none x) (h.symm.trans ((T.interior _ p.property).2 hn))
      calc
        p.val = p.val.normalize := (canonical_below T p.property).symm
        _ = _ := by rw [p.val.normalize_node, h, empty, Multiset.map_zero]
    obtain ⟨s, hs, hx⟩ := T.covers x
    exact ⟨⟨s, hs⟩, hx, fun p hp => Subtype.ext ((leaf p hp).trans (leaf ⟨s, hs⟩ hx).symm)⟩

/-- For a binary MUL-tree over at least two taxa, the fold-up is a phylogenetic network exactly
when no two distinct occurrences with a common parent root isomorphic pendant subtrees. The
root and every internal vertex have two children. Every taxon occurs on a leaf; the same taxon
may occur repeatedly in the tree. The conclusion includes all network conditions, in particular
absence of parallel arcs and bijective labelling of the folded leaves.
Sources: Huber, Moulton, Steel and Wu (2016), Proposition 1,
https://doi.org/10.1007/s00285-016-0993-5. -/
theorem fold_isPhylogenetic_iff_noIsomorphicSiblings {X : Type*} (T : BinaryMUL X) :
    (fold T.toResolvedMUL).IsPhylogenetic ↔ T.NoIsomorphicSiblings := by
  let R := T.toResolvedMUL
  let F := fold R
  have nd (p) : (F.dag.next p).Nodup ↔ p.val.children.Nodup := by
    rw [← R.tree.subChildren_val p, Multiset.nodup_map_iff_of_injective Subtype.val_injective]; rfl
  constructor
  · intro hf s hs
    rw [normalize_children_of_below R hs]
    exact (nd ⟨s, hs⟩).1 (F.nodup_compressed hf (fun _ => ⟨PEmpty.elim⟩) ⟨s, hs⟩)
  · intro siblings
    refine ⟨(fold_isXNetwork_and_degrees R).1, simple_of_rows F fun p => (nd p).2 ?_⟩
    simpa only [normalize_children_of_below R p.property] using siblings p.val p.property

/-- The two-leaf tree is semi-resolved and stable, yet its distinct non-root vertices `1` and `2`
are leaves of different labels with identical (empty) sets of children. Thus clause (iii) of
Theorem 1 cannot include leaves, which §2 includes among tree vertices.
Sources: Counterexample derived here to the literal wording of Huber et al. (2016), Theorem 1(iii),
https://doi.org/10.1007/s00285-016-0993-5. -/
theorem twoLeafTree_requires_nonleaf : ∃ h : twoLeafTree.SemiResolved, twoLeafTree.Stable h ∧
    (1 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ twoLeafTree.root ∧ (2 : Fin 3) ≠ twoLeafTree.root ∧
    twoLeafTree.dag.label 1 = some 0 ∧ twoLeafTree.dag.label 2 = some 1 ∧
    twoLeafTree.dag.next 1 = 0 ∧ twoLeafTree.dag.next 2 = 0 ∧ twoLeafTree.SameChildren 1 2 := by
  have hr := rooted_of_numbering twoLeafTree (by decide)
  have hc : twoLeafTree.Compressed := fun _ => ⟨PEmpty.elim⟩
  have ok : twoLeafTree.IsPhylogenetic :=
    Network.flat_phylogenetic twoLeafTree.dag 0 hr (by decide) (by decide) (by decide) (by decide)
      (by unfold ExistsUnique; decide) (by decide)
  have h : twoLeafTree.SemiResolved := ⟨ok, by unfold Network.HasSemiResolvedDegrees; decide⟩
  have sep : twoLeafTree.Separated := by
    intro v w hv hw lv lw _
    have impossible : ∀ a, a ≠ twoLeafTree.root → twoLeafTree.dag.label a ≠ none := by decide
    exact (impossible v hv lv).elim
  exact ⟨h, (twoLeafTree.stable_characterization h).2.mpr ⟨hc, sep⟩, by decide, by decide,
    by decide, rfl, rfl, rfl, rfl, (twoLeafTree.sameChildren_compressed hc 1 2).2 (by decide)⟩

namespace Network

/-- A binary phylogenetic network is semi-resolved, has a root of out-degree two, and has two
distinct parents at every reticulation (terminal or stacked). Counting parents counts incoming
arcs because the underlying phylogenetic network has no parallel arcs.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
structure Binary {V X : Type*} (N : Network V X) : Prop extends N.SemiResolved where
  /-- The root has exactly two outgoing arcs.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  rootBinary : (N.dag.next N.root).card = 2
  /-- Every reticulation has exactly two distinct parents in the expanded graph.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  reticBinary : ∀ k, ∃ a b : N.Vertex, a ≠ b ∧ ∀ x, N.Adj x (.inr k) ↔ x = a ∨ x = b

/-- Every reticulation has a tree-vertex sibling: some parent has arcs both to the reticulation
and to a tree vertex. The two children are distinct by vertex type.
Sources: Huber et al. (2016), §4, https://doi.org/10.1007/s00285-016-0993-5. -/
def TreeSibling {V X : Type*} (N : Network V X) : Prop :=
  ∀ k, ∃ (p : N.Vertex) (s : V), N.Adj p (.inr k) ∧ N.Adj p (.inl s)

/-- Each non-leaf vertex, including each reticulation and the root, has at least one tree-vertex
child in the expanded graph.
Sources: Huber et al. (2016), §4, https://doi.org/10.1007/s00285-016-0993-5. -/
def TreeChild {V X : Type*} (N : Network V X) : Prop :=
  ∀ p q, N.Adj p q → ∃ t : V, N.Adj p (.inl t)

private theorem direct_tree_child {V X : Type*} (N : Network V X) {u d : V}
    (ha : N.Adj (.inl u) (.inl d)) : d ∈ N.dag.next u ∧ ¬N.HasTerminal d := by
  classical
  obtain ⟨t, i, hi⟩ := ha
  cases e : N.entry u t i with
  | some k => simp [portVertex, e] at hi
  | none =>
    by_cases ht : N.HasTerminal t
    · simp [portVertex, e, ht] at hi
    · have te : t = d := by simpa [portVertex, e, ht] using hi
      subst d
      exact ⟨Multiset.count_pos.mp (Nat.zero_lt_of_lt i.isLt), ht⟩

/-- Every binary, compressed, tree-sibling phylogenetic network is stable. If two distinct
non-leaf tree vertices had the same children, every shared child would be a reticulation. Its
two parents would already be accounted for, so it could not have a tree-vertex sibling.
Sources: Huber, Moulton, Steel and Wu (2016), Corollary 1,
https://doi.org/10.1007/s00285-016-0993-5. -/
theorem stable_of_binary_compressed_treeSibling {V X : Type*} (N : Network V X) (h : N.Binary)
    (hc : N.Compressed) (sib : N.TreeSibling) : N.Stable h.toSemiResolved := by
  apply (N.stable_characterization h.toSemiResolved).2.mpr
  refine ⟨hc, ?_⟩
  intro v w _ _ lv _ twins
  by_contra ne
  have same := (N.sameChildren_iff_adj v w).mp twins
  have noTree (s : V) (av : N.Adj (.inl v) (.inl s)) : False := by
    obtain ⟨hv, nt⟩ := N.direct_tree_child av
    have hw := (N.direct_tree_child ((same _).mp av)).1
    exact nt (Or.inr (Or.inl ⟨v, w, ne, hv, hw⟩))
  obtain ⟨t, ht⟩ := Multiset.exists_mem_of_ne_zero ((h.interior v).mp lv)
  classical
  let i : Fin (multiplicity N.dag v t) := ⟨0, Multiset.count_pos.mpr ht⟩
  have av : N.Adj (.inl v) (N.portVertex ⟨t, N.entry v t i⟩) := ⟨t, i, rfl⟩
  cases eb : N.portVertex ⟨t, N.entry v t i⟩ with
  | inl s => exact noTree s (eb ▸ av)
  | inr k =>
    have vk : N.Adj (.inl v) (.inr k) := eb ▸ av
    have wk := (same _).mp vk
    obtain ⟨p, s, pk, ps⟩ := sib k
    obtain ⟨a, b, _, parents⟩ := h.reticBinary k
    have pv := (parents _).mp vk
    have pw := (parents _).mp wk
    have pp := (parents _).mp pk
    have different : (Sum.inl v : N.Vertex) ≠ .inl w := fun he => ne (Sum.inl.inj he)
    have ep : p = .inl v ∨ p = .inl w := by grind
    rcases ep with rfl | rfl
    · exact noTree s ps
    · exact noTree s ((same _).mpr ps)

/-- In particular every binary compressed tree-child phylogenetic network is stable. At any
parent of a reticulation the tree-child hypothesis supplies a different, tree-type child.
Sources: Huber et al. (2016), §4, Corollary 1, https://doi.org/10.1007/s00285-016-0993-5. -/
theorem stable_of_binary_compressed_treeChild {V X : Type*} (N : Network V X) (h : N.Binary)
    (hc : N.Compressed) (child : N.TreeChild) : N.Stable h.toSemiResolved := by
  apply N.stable_of_binary_compressed_treeSibling h hc
  intro k
  obtain ⟨p, _, _, parents⟩ := h.reticBinary k
  have pk := (parents p).mpr (Or.inl rfl)
  obtain ⟨t, pt⟩ := child p (.inr k) pk
  exact ⟨p, t, pk, pt⟩

end Network

private theorem port_membership {V X : Type*} (N : Network V X) (u t : V)
    (route z : Option (N.stack t)) (const : ∀ i, N.entry u t i = route) :
    N.Adj (.inl u) (N.portVertex ⟨t, z⟩) ↔ t ∈ N.dag.next u ∧ route = z := by
  classical
  rw [N.adj_port_iff]
  constructor
  · rintro ⟨i, h⟩
    exact ⟨Multiset.count_pos.mp (Nat.zero_lt_of_lt i.isLt), (const i).symm.trans h⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨0, Multiset.count_pos.mpr h⟩, const _⟩

private theorem final_membership {V X : Type*} (N : Network V X) (hc : N.Compressed)
    (u t : V) : N.Adj (.inl u) (N.portVertex ⟨t, none⟩) ↔ t ∈ N.dag.next u := by
  have const (i) : N.entry u t i = none := by
    cases N.entry u t i with
    | none => rfl
    | some h => exact ((hc t).false h).elim
  simpa only [and_true] using port_membership N u t none none const

private theorem adj_retic {V X : Type*} (N : Network V X) (hc : N.Compressed)
    (u t : V) (ht : N.HasTerminal t) : N.Adj (.inl u) (.inr (.inl ⟨t, ht⟩)) ↔ t ∈ N.dag.next u := by
  simpa [Network.portVertex, ht] using final_membership N hc u t

private theorem adj_tree {V X : Type*} (N : Network V X) (hc : N.Compressed) (u s : V) :
    N.Adj (.inl u) (.inl s) ↔ s ∈ N.dag.next u ∧ ¬N.HasTerminal s := by
  refine ⟨N.direct_tree_child, ?_⟩
  rintro ⟨h, ht⟩
  simpa [Network.portVertex, ht] using (final_membership N hc u s).2 h

private theorem sibling_rows {V X : Type*} (N : Network V X) (hc : N.Compressed) :
    N.TreeSibling ↔ ∀ t, N.HasTerminal t → ∃ u s,
      t ∈ N.dag.next u ∧ s ∈ N.dag.next u ∧ ¬N.HasTerminal s := by
  constructor
  · intro sib t ht
    obtain ⟨p, s, pt, ps⟩ := sib (.inl ⟨t, ht⟩)
    cases p with
    | inl u => exact ⟨u, s, (adj_retic N hc ..).1 pt, (adj_tree N hc ..).1 ps⟩
    | inr k => exact ((N.compressed_iff_no_reticulation_arc.1 hc) k _ pt).elim
  · rintro h (⟨t, ht⟩ | ⟨t, k⟩)
    · obtain ⟨u, s, hu, hs⟩ := h t ht
      exact ⟨.inl u, s, (adj_retic N hc ..).2 hu, (adj_tree N hc ..).2 hs⟩
    · exact ((hc t).false k).elim

private theorem binary_rows {V X : Type*} (N : Network V X) (h : N.SemiResolved)
    (hc : N.Compressed) (root : (N.dag.next N.root).card = 2)
    (pairs : ∀ t, N.HasTerminal t → ∃ a b : V, a ≠ b ∧ ∀ u, t ∈ N.dag.next u ↔ u = a ∨ u = b) :
    N.Binary := by
  refine ⟨h, root, ?_⟩
  rintro (⟨t, ht⟩ | ⟨t, k⟩)
  · obtain ⟨a, b, ne, inc⟩ := pairs t ht
    refine ⟨.inl a, .inl b, fun e => ne (Sum.inl.inj e), ?_⟩
    rintro (u | k)
    · simpa only [adj_retic N hc u t ht, Sum.inl.injEq] using inc u
    · simp [((N.compressed_iff_no_reticulation_arc).1 hc) k]
  · exact ((hc t).false k).elim

/-- The four-taxon network of Figure 4(i). Vertices `7,8,9,10` carry `a,b,c,d`; vertices `5`
and `6` have the same two reticulation children, above `b,c`. The outside parents `3,2` contribute
an ordinary leaf sibling to those reticulations. Both reticulations have three incoming arcs.
Sources: Huber et al. (2016), Figure 4(i), https://doi.org/10.1007/s00285-016-0993-5. -/
def fourTaxonTwins : Network (Fin 11) (Fin 4) :=
  let labels := ![none, none, none, none, none, none, none, some 0, some 1, some 2, some 3]
  let rows : Fin 11 → Multiset (Fin 11) :=
    ![{1, 2}, {3, 4}, {9, 10}, {7, 8}, {5, 6}, {8, 9}, {8, 9}, 0, 0, 0, 0]
  Network.flat (Branching.ofForwardRows labels rows (by decide)) 0

/-- The four-taxon network in Figure 4(i) is semi-resolved, compressed and tree-sibling but not
stable (and not binary). Its two middle tree vertices enter the same reticulations. This is a
counterexample to dropping the binary hypothesis from the compressed tree-sibling corollary.
Sources: Huber et al. (2016), Figure 4(i) and §4, https://doi.org/10.1007/s00285-016-0993-5. -/
theorem fourTaxonTwins_treeSibling_not_stable : ∃ h : fourTaxonTwins.SemiResolved,
    fourTaxonTwins.Compressed ∧ fourTaxonTwins.TreeSibling ∧ ¬fourTaxonTwins.Stable h ∧
    ¬fourTaxonTwins.Binary := by
  let N := fourTaxonTwins
  have hr := rooted_of_numbering N (by decide)
  have hp : N.IsPhylogenetic := Network.flat_phylogenetic N.dag 0 hr (by decide) (by decide)
    (by decide) (by decide) (by unfold ExistsUnique; decide) (by decide)
  have h : N.SemiResolved := ⟨hp, by unfold Network.HasSemiResolvedDegrees; decide⟩
  have hc : N.Compressed := fun _ => ⟨PEmpty.elim⟩
  have empty (t : Fin 11) : ¬Nonempty (N.stack t) := fun ⟨k⟩ => nomatch k
  have sib : N.TreeSibling := by
    apply (sibling_rows N hc).2
    simp only [Network.HasTerminal, empty, false_or]
    decide
  have unstable : ¬N.Stable h := by
    intro st
    have sep := ((N.stable_characterization h).2.mp st).2
    have clash := sep 5 6 (by decide) (by decide) rfl rfl
      ((N.sameChildren_compressed hc 5 6).2 (fun _ => Iff.rfl))
    exact (by decide : (5 : Fin 11) ≠ 6) clash
  exact ⟨h, hc, sib, unstable,
    fun hb => unstable (N.stable_of_binary_compressed_treeSibling hb hc sib)⟩

/-- A three-taxon network: three tree vertices `2,3,4` enter the three distinct pairs of
reticulations above leaves `5,6,7`. Each reticulation has two parents, whose other children
are also reticulations. This is an independent construction, not a transcription of a figure.
Sources: Witness derived here for the existence assertion after Corollary 1 of Huber et al.
(2016), https://doi.org/10.1007/s00285-016-0993-5. -/
def threePairNetwork : Network (Fin 8) (Fin 3) :=
  let labels := ![none, none, none, none, none, some 0, some 1, some 2]
  let rows : Fin 8 → Multiset (Fin 8) := ![{1, 2}, {3, 4}, {6, 7}, {5, 6}, {5, 7}, 0, 0, 0]
  Network.flat (Branching.ofForwardRows labels rows (by decide)) 0

/-- The three-pair network on three taxa is binary, compressed and stable, but not tree-sibling.
Its tree vertices have distinct nonempty child sets and its three reticulations lack tree siblings.
Sources: Independent witness for Huber et al. (2016), assertion after Corollary 1,
https://doi.org/10.1007/s00285-016-0993-5. -/
theorem threePairNetwork_stable_not_treeSibling : ∃ h : threePairNetwork.Binary,
    threePairNetwork.Compressed ∧ threePairNetwork.Stable h.toSemiResolved ∧
    ¬threePairNetwork.TreeSibling := by
  let N := threePairNetwork
  have hr := rooted_of_numbering N (by decide)
  have hp : N.IsPhylogenetic := Network.flat_phylogenetic N.dag 0 hr (by decide) (by decide)
    (by decide) (by decide) (by unfold ExistsUnique; decide) (by decide)
  have hs : N.SemiResolved := ⟨hp, by unfold Network.HasSemiResolvedDegrees; decide⟩
  have hc : N.Compressed := fun _ => ⟨PEmpty.elim⟩
  have empty (t : Fin 8) : ¬Nonempty (N.stack t) := fun ⟨k⟩ => nomatch k
  have term : ∀ t, N.HasTerminal t ↔ 5 ≤ t.val := by
    simp only [Network.HasTerminal, empty, false_or]; decide
  have binary : N.Binary := by
    apply binary_rows N hs hc (by decide)
    simp only [term]; decide
  have sep : N.Separated := by
    intro v w _ _ lv lw hit
    have distinct : ∀ a b, N.dag.label a = none → N.dag.label b = none →
        (∀ x, x ∈ N.dag.next a ↔ x ∈ N.dag.next b) → a = b := by decide
    exact distinct v w lv lw ((N.sameChildren_compressed hc v w).1 hit)
  refine ⟨binary, hc, (N.stable_characterization hs).2.mpr ⟨hc, sep⟩, ?_⟩
  rw [sibling_rows N hc]; simp only [term]; decide

/-- A three-taxon binary network with a stack above taxon `c` (vertex `6`). In the reduced
rows `0 → 1,c`, `1 → 2,c`, `2 → 3,c`, `3 → a,b`, routes from `1,2` to `c` enter the upper
reticulation; the root routes directly to the lower one. The upper feeds the lower, which feeds
`c`. This independently specified witness illustrates the compression hypothesis.
Sources: Derived here from Huber et al. (2016), Theorem 1 and Corollary 1,
https://doi.org/10.1007/s00285-016-0993-5. -/
def serialHybridNetwork : Network (Fin 7) (Fin 3) where
  dag := Branching.ofForwardRows ![none, none, none, none, some 0, some 1, some 2]
    ![{1, 6}, {2, 6}, {3, 6}, {4, 5}, 0, 0, 0] (by decide)
  root := 0
  stack t := PLift (t = 6)
  down _ _ := none
  entry u t _ := if h : t = 6 ∧ u ≠ 0 then some ⟨h.1⟩ else none

private def firstSlot {V X : Type*} (N : Network V X) (u t : V) (h : t ∈ N.dag.next u) :
    Fin (multiplicity N.dag u t) := by classical exact ⟨0, Multiset.count_pos.mpr h⟩

private theorem serial_resolved : serialHybridNetwork.SemiResolved := by
  let N := serialHybridNetwork
  have hr := rooted_of_numbering N (by decide)
  have sx : N.IsXNetwork := by
    refine ⟨inferInstance, hr, by decide, by decide, by decide, by decide,
      by unfold ExistsUnique; decide, inferInstance, ?_, ?_, ?_, ?_⟩
    · intro t; exact inferInstanceAs (Finite (PLift (t = 6)))
    · intro t; exact ⟨fun a => .intro a fun b h => nomatch h⟩
    · rintro t ⟨rfl⟩
      let a : N.Incoming 6 (some ⟨rfl⟩) := .inl ⟨1, ⟨firstSlot N 1 6 (by decide), rfl⟩⟩
      let b : N.Incoming 6 (some ⟨rfl⟩) := .inl ⟨2, ⟨firstSlot N 2 6 (by decide), rfl⟩⟩
      exact ⟨⟨a, b, fun he => (by decide : (1 : Fin 7) ≠ 2) (congrArg Sigma.fst (Sum.inl.inj he))⟩⟩
    · rintro t ⟨⟨rfl⟩⟩
      let a : N.Incoming 6 none := .inl ⟨0, ⟨firstSlot N 0 6 (by decide), rfl⟩⟩
      let b : N.Incoming 6 none := .inr ⟨⟨rfl⟩, rfl⟩
      exact ⟨⟨a, b, fun he => nomatch he⟩⟩
  exact ⟨⟨sx, simple_of_rows N (by decide)⟩, by unfold Network.HasSemiResolvedDegrees; decide⟩

/-- The serial-hybrid network is binary and tree-sibling but is neither compressed nor stable.
The upper reticulation has parents `1,2`; the lower has parents the root and the upper
reticulation. Tree vertices `2` and `1`, respectively, witness the tree-sibling condition.
Sources: Independent witness derived here for the role of compression in Huber et al. (2016),
Theorem 1 and Corollary 1, https://doi.org/10.1007/s00285-016-0993-5. -/
theorem serialHybridNetwork_treeSibling_not_stable : ∃ h : serialHybridNetwork.Binary,
    serialHybridNetwork.TreeSibling ∧ ¬serialHybridNetwork.Compressed ∧
    ¬serialHybridNetwork.Stable h.toSemiResolved := by
  let N := serialHybridNetwork
  have inhab (t : Fin 7) : Nonempty (N.stack t) ↔ t = 6 :=
    ⟨fun ⟨h⟩ => h.down, fun e => ⟨⟨e⟩⟩⟩
  have term : ∀ t, N.HasTerminal t ↔ t = 6 := by
    simp only [Network.HasTerminal, inhab]; decide
  let low : {t // N.HasTerminal t} ⊕ (Σ t, N.stack t) := .inl ⟨6, (term 6).2 rfl⟩
  let high : {t // N.HasTerminal t} ⊕ (Σ t, N.stack t) := .inr ⟨6, ⟨rfl⟩⟩
  have cover (k) : k = low ∨ k = high := by
    rcases k with ⟨t, ht⟩ | ⟨t, ⟨e⟩⟩
    · obtain rfl := (term t).1 ht; exact Or.inl rfl
    · subst t; exact Or.inr rfl
  have port : N.portVertex ⟨6, none⟩ = .inr low := by simp [Network.portVertex, (term 6).2 rfl, low]
  let route (u : Fin 7) : Option (N.stack 6) := if u = 0 then none else some ⟨rfl⟩
  have entry (u : Fin 7) (i) : N.entry u 6 i = route u := by
    by_cases e : u = 0 <;> simp [N, serialHybridNetwork, route, e]
  have dest : ∀ u : Fin 7, 6 ∈ N.dag.next u ↔ u = 0 ∨ u = 1 ∨ u = 2 := by decide
  have above (p : N.Vertex) : N.Adj p (.inr high) ↔ p = .inl 1 ∨ p = .inl 2 := by
    rcases p with u | k
    · change N.Adj (.inl u) (N.portVertex ⟨6, some ⟨rfl⟩⟩) ↔ _
      rw [port_membership N u 6 (route u) _ (entry u), dest]
      by_cases e : u = 0 <;> simp [route, e] <;> tauto
    · rcases cover k with rfl | rfl
      · simp [Network.Adj, low, high]
      · change (.inr high : N.Vertex) = N.portVertex ⟨6, none⟩ ↔ _
        rw [port]; simp [low, high]
  have below (p : N.Vertex) : N.Adj p (.inr low) ↔ p = .inl 0 ∨ p = .inr high := by
    rcases p with u | k
    · rw [← port, port_membership N u 6 (route u) _ (entry u), dest]
      by_cases e : u = 0 <;> simp [route, e] <;> tauto
    · rcases cover k with rfl | rfl
      · simp [Network.Adj, low, high]
      · change (.inr low : N.Vertex) = N.portVertex ⟨6, none⟩ ↔ _
        rw [port]; simp
  have h : N.Binary := by
    refine ⟨serial_resolved, by decide, fun k => ?_⟩
    rcases cover k with rfl | rfl
    · exact ⟨.inl 0, .inr high, by simp, below⟩
    · exact ⟨.inl 1, .inl 2, by simp, above⟩
  have sib : N.TreeSibling := by
    intro k
    rcases cover k with rfl | rfl
    · refine ⟨.inl 0, 1, (below _).2 (Or.inl rfl), 1, firstSlot N 0 1 (by decide), ?_⟩
      change N.portVertex ⟨1, none⟩ = .inl 1
      simp [Network.portVertex, term]
    · refine ⟨.inl 1, 2, (above _).2 (Or.inl rfl), 2, firstSlot N 1 2 (by decide), ?_⟩
      change N.portVertex ⟨2, none⟩ = .inl 2
      simp [Network.portVertex, term]
  have nc : ¬N.Compressed := fun hc => (hc 6).false ⟨rfl⟩
  exact ⟨h, sib, nc, fun st => nc ((N.stable_iff_compressed_irreducible h.toSemiResolved).1 st).1⟩

end StablePhylogenetics
