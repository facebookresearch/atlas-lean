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

/-- In a finite routed network the root reaches all tree vertices, has no incoming arcs and has
at least two children. Other tree vertices have zero or at least two outgoing arcs. Labels give a
bijection from leaves to `X`, which has at least two elements. No outgoing pair is parallel.
Reticulation stacks are finite, terminate at their terminal reticulation, and all reticulations
have at least two incoming arcs. Without a stack a terminal reticulation is inserted exactly
when at least two arcs reach that endpoint, so its degree bound holds by construction.
Sources: Huber et al. (2016), §2, definition of a phylogenetic network,
https://doi.org/10.1007/s00285-016-0993-5. -/
structure IsPhylogenetic {V X : Type*} (N : Network V X) : Prop where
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
  /-- No two outgoing arcs of one tree vertex have the same immediate child.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  simple : ∀ u t, Function.Injective (N.entry u t)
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

/-- A semi-resolved phylogenetic network satisfies all `IsPhylogenetic` conditions and its
non-root tree vertices that are not leaves have exactly two outgoing arcs.
Sources: Huber et al. (2016), §3 and Theorem 1, https://doi.org/10.1007/s00285-016-0993-5. -/
structure SemiResolved {V X : Type*} (N : Network V X) : Prop extends N.IsPhylogenetic where
  /-- Non-root, non-leaf tree vertices have precisely two outgoing arcs.
Sources: Huber et al. (2016), §2, https://doi.org/10.1007/s00285-016-0993-5. -/
  binaryFork : ∀ v, v ≠ N.root → N.dag.label v = none → (N.dag.next v).card = 2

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

/-- In any routed presentation, two tree vertices have the same child sets exactly when their
ordinary outgoing adjacency predicates agree on every expanded vertex, reticulations included.
Sources: Huber et al. (2016), Theorem 1(iii), https://doi.org/10.1007/s00285-016-0993-5. -/
theorem sameChildren_iff_adj {V X : Type*} (N : Network V X) (v w : V) : N.SameChildren v w ↔
    ∀ b, N.Adj (.inl v) b ↔ N.Adj (.inl w) b := by
  have dest (u t : V) (z : Option (N.stack t)) :
      N.Adj (.inl u) (N.portVertex ⟨t, z⟩) ↔ ∃ i, N.entry u t i = z := by
    constructor
    · rintro ⟨a, i, hi⟩
      have p := N.port_injective hi
      cases p
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨t, i, rfl⟩
  constructor
  · intro h b
    constructor
    · rintro ⟨t, i, rfl⟩
      exact (dest ..).2 ((h t _).1 ⟨i, rfl⟩)
    · rintro ⟨t, i, rfl⟩
      exact (dest ..).2 ((h t _).2 ⟨i, rfl⟩)
  · exact fun h t z => (dest v t z).symm.trans ((h _).trans (dest w t z))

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
    apply (h.interior v).2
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

/-- Unfolding the fold-up of a semi-resolved MUL-tree recovers the original unordered labelled
tree. The fold-up itself need not be free of parallel arcs.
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

/-- A finite rooted labelled skeleton, without multiple arcs, gives a phylogenetic network by
flat routing if the root has in-degree zero and out-degree at least two, there are no unary tree
vertices, and labels are a bijection from the leaves to a set of at least two taxa.
Sources: Derived from Huber et al. (2016), §§2–3, https://doi.org/10.1007/s00285-016-0993-5. -/
theorem Network.flat_phylogenetic {V X : Type*} [Finite V] [Nontrivial X]
    (B : Branching V (Option X)) (r : V) (hr : (Network.flat B r).Rooted)
    (src : ∀ u, r ∉ B.next u) (fork : 2 ≤ (B.next r).card) (arity : ∀ v, (B.next v).card ≠ 1)
    (lab : ∀ v, B.label v = none ↔ B.next v ≠ 0) (bij : ∀ x, ∃! v, B.label v = some x)
    (simplicity : ∀ v, (B.next v).Nodup) : (Network.flat B r).IsPhylogenetic := by
  classical
  refine ⟨inferInstance, hr, src, fork, arity, lab, bij, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intro u t i j _
    apply Fin.ext
    have hn : multiplicity B u t ≤ 1 := Multiset.nodup_iff_count_le_one.mp (simplicity u) t
    have hi := i.isLt
    have hj := j.isLt
    change i.val < multiplicity B u t at hi
    change j.val < multiplicity B u t at hj
    omega
  · intro _; exact inferInstanceAs (Finite PEmpty)
  · intro _; exact ⟨fun z => nomatch z⟩
  · intro _ z; exact nomatch z
  · rintro _ ⟨z⟩; exact nomatch z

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
  have h : twoLeafTree.SemiResolved := ⟨ok, by decide⟩
  have sep : twoLeafTree.Separated := by
    intro v w hv hw lv lw _
    have impossible : ∀ a, a ≠ twoLeafTree.root → twoLeafTree.dag.label a ≠ none := by decide
    exact (impossible v hv lv).elim
  exact ⟨h, (twoLeafTree.stable_characterization h).2.mpr ⟨hc, sep⟩, by decide, by decide,
    by decide, rfl, rfl, rfl, rfl, (twoLeafTree.sameChildren_compressed hc 1 2).2 (by decide)⟩

end StablePhylogenetics
