/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.FiniteMultigraph
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.ENat.Basic

/-!
# Tree bisection and reconnection on proper unrooted networks

An endpoint-map presentation retains individual parallel edges. Subdivision and insertion use
fresh vertices and edges; isomorphisms forget their names, but preserve every leaf label.
Intermediate graphs in a relocation need not be connected. Networks *between* moves must be
connected, binary, loopless and proper.

Sources: R. Janssen and J. Klawitter, *Rearrangement operations on unrooted phylogenetic networks*,
arXiv:1906.04468v2, §2 and Lemma 4.5.
-/

@[expose] public section

namespace Phylogenetics.UnrootedTBR

open EndpointMapMultigraph

/-- A finite undirected multigraph with a vertex designated for each taxon in `X`. Parallel edges
have distinct identities. This presentation also admits the incomplete graphs during surgery.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, §2 (phylogenetic networks, suboperations). -/
structure Diagram (X : Type) where
  /-- The finite endpoint-map multigraph. -/
  graph : FiniteMultigraph
  /-- Vertex designated by each taxon. -/
  label : X → graph.Vertex

namespace Diagram

/-- An isomorphism of finite diagrams on the same taxa consists of bijections on vertices and
edges preserving the unordered ends of every edge and the vertex designated by every taxon.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, §2 (embedding and labels). -/
def Iso {X : Type} (D F : Diagram X) : Prop :=
  ∃ (v : D.graph.Vertex ≃ F.graph.Vertex) (e : D.graph.Edge ≃ F.graph.Edge),
    (∀ x, v (D.label x) = F.label x) ∧ ∀ a,
      (v (D.graph.end₁ a) = F.graph.end₁ (e a) ∧ v (D.graph.end₂ a) = F.graph.end₂ (e a)) ∨
      (v (D.graph.end₁ a) = F.graph.end₂ (e a) ∧ v (D.graph.end₂ a) = F.graph.end₁ (e a))

/-- The signed edge surplus of a finite diagram is `|E| − |V| + 1`. On a connected nonempty
network this is its reticulation number; the signed value also applies to surgery intermediates.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, §2 (tiers). -/
noncomputable def surplus {X : Type} (D : Diagram X) : ℤ :=
  (Nat.card D.graph.Edge : ℤ) - Nat.card D.graph.Vertex + 1

/-- A label-preserving diagram isomorphism leaves the signed edge surplus unchanged.
Sources: Derived here from the edge and vertex bijections and the tier formula in
Janssen and Klawitter, arXiv:1906.04468v2, §2. -/
theorem Iso.surplus_eq {X : Type} {D F : Diagram X} (h : D.Iso F) : D.surplus = F.surplus := by
  obtain ⟨v, e, _, _⟩ := h
  simp only [surplus, Nat.card_congr v, Nat.card_congr e]

/-- Subdividing edge `a` of a finite diagram replaces it, with its ends `p,q`, by `p–u–q` for
one fresh vertex `u`. The other edge identities and all taxon labels are carried along.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, §2 (suboperations). -/
def subdivide {X : Type} (D : Diagram X) (a : D.graph.Edge) : Diagram X where
  graph := {
    Vertex := Option D.graph.Vertex
    Edge := Option D.graph.Edge
    vertexFintype := inferInstance
    edgeFintype := inferInstance
    vertexDecEq := inferInstance
    edgeDecEq := inferInstance
    end₁ := fun e => e.elim none (fun b => some (D.graph.end₁ b))
    end₂ := fun e => e.elim (some (D.graph.end₂ a)) (fun b =>
      if b = a then none else some (D.graph.end₂ b)) }
  label := fun x => some (D.label x)

/-- Insert a fresh edge between the chosen vertices `u,v` without changing the vertices, the
previous edges, or any label. The edge is new even if its endpoints already share an edge.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, §2 (TBR). -/
def insertEdge {X : Type} (D : Diagram X) (u v : D.graph.Vertex) : Diagram X where
  graph := {
    Vertex := D.graph.Vertex
    Edge := Option D.graph.Edge
    vertexFintype := inferInstance
    edgeFintype := inferInstance
    vertexDecEq := inferInstance
    edgeDecEq := inferInstance
    end₁ := fun e => e.elim u D.graph.end₁
    end₂ := fun e => e.elim v D.graph.end₂ }
  label := D.label

/-- Subdividing any edge leaves the signed edge surplus unchanged.
Sources: Derived here from Janssen and Klawitter, arXiv:1906.04468v2, §2 (tiers, subdivision). -/
@[simp] theorem surplus_subdivide {X : Type} (D : Diagram X) (a : D.graph.Edge) :
    (D.subdivide a).surplus = D.surplus := by
  change (Nat.card (Option D.graph.Edge) : ℤ) - Nat.card (Option D.graph.Vertex) + 1 =
    (Nat.card D.graph.Edge : ℤ) - Nat.card D.graph.Vertex + 1
  simp only [Nat.card_eq_fintype_card, Fintype.card_option, Nat.cast_add, Nat.cast_one]
  omega

/-- Inserting an edge between any two vertices increases the signed edge surplus by one.
Sources: Derived here from Janssen and Klawitter, arXiv:1906.04468v2, §2 (tiers, TBR). -/
@[simp] theorem surplus_insertEdge {X : Type} (D : Diagram X) (u v : D.graph.Vertex) :
    (D.insertEdge u v).surplus = D.surplus + 1 := by
  change (Nat.card (Option D.graph.Edge) : ℤ) - Nat.card D.graph.Vertex + 1 =
    (Nat.card D.graph.Edge : ℤ) - Nat.card D.graph.Vertex + 1 + 1
  simp only [Nat.card_eq_fintype_card, Fintype.card_option, Nat.cast_add, Nat.cast_one]
  omega

/-- Attach an internal edge to a diagram by subdividing one edge, subdividing any edge of that
result, then joining the two fresh vertices. The result is taken up to label-preserving isomorphism.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, §2 (TBR⁺). -/
def Attaches {X : Type} (D F : Diagram X) : Prop :=
  ∃ (a : D.graph.Edge) (b : (D.subdivide a).graph.Edge),
    (((D.subdivide a).subdivide b).insertEdge (some none) none).Iso F

/-- A pendant attachment places taxon `x` at its designated vertex, isolated in the residual
multigraph, by joining that vertex to a fresh subdivision vertex, up to labelled isomorphism.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, §2 (external TBR⁰). -/
def AttachesLeaf {X : Type} (D F : Diagram X) (x : X) : Prop :=
  (∀ e, D.graph.end₁ e ≠ D.label x ∧ D.graph.end₂ e ≠ D.label x) ∧
    ∃ a : D.graph.Edge, ((D.subdivide a).insertEdge none (some (D.label x))).Iso F

/-- A binary network presentation is nonempty, connected and loopless. The labels biject onto
its degree-one vertices and all remaining vertices have degree three. It is proper: each cut
consisting of a single edge has a labelled vertex on either side.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, §2 (phylogenetic networks). -/
structure IsProperBinary {X : Type} (D : Diagram X) : Prop where
  nonempty : Nonempty D.graph.Vertex
  connected : ∀ u v, Relation.ReflTransGen
    (AdjacentUsing D.graph.end₁ D.graph.end₂ Finset.univ) u v
  loopless : ∀ e, D.graph.end₁ e ≠ D.graph.end₂ e
  labels : Function.Injective D.label
  leaves : ∀ v, v ∈ Set.range D.label ↔ degreeWithin D.graph.end₁ D.graph.end₂ Finset.univ v = 1
  binary : ∀ v, v ∉ Set.range D.label → degreeWithin D.graph.end₁ D.graph.end₂ Finset.univ v = 3
  proper : ∀ S : Finset D.graph.Vertex, D.graph.cutSize S = 1 →
    (∃ x, D.label x ∈ S) ∧ ∃ y, D.label y ∉ S

end Diagram

/-- The proper unrooted binary networks on `X` are the labelled finite diagrams satisfying the
connectivity, degree, loop and cut-edge conditions of `Diagram.IsProperBinary`.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, §2 (the space of networks). -/
abbrev Network (X : Type) := {D : Diagram X // D.IsProperBinary}

/-- The three kinds of network TBR are addition, relocation (internal or pendant), and deletion.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, §2 (TBR). -/
inductive Kind where
  | add | move | delete
  deriving DecidableEq

/-- A TBR on proper networks is an attachment, its inverse, or a relocation. For an internal
relocation both networks attach to the same loopless residual graph. For a pendant relocation
they regraft the same leaf of that residual graph. Intermediate networks must remain proper.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, §2 (the four TBR operations). -/
def Step {X : Type} (k : Kind) (N M : Network X) : Prop :=
  match k with
  | .add => N.val.Attaches M.val
  | .delete => M.val.Attaches N.val
  | .move => ∃ D : Diagram X, (∀ e, D.graph.end₁ e ≠ D.graph.end₂ e) ∧
      ((D.Attaches N.val ∧ D.Attaches M.val) ∨
        ∃ x, D.AttachesLeaf N.val x ∧ D.AttachesLeaf M.val x)

private theorem attaches_surplus {X : Type} {D F : Diagram X} (h : D.Attaches F) :
    F.surplus = D.surplus + 1 := by
  obtain ⟨a, b, h⟩ := h
  simpa using h.surplus_eq.symm

private theorem attachesLeaf_surplus {X : Type} {D F : Diagram X} {x : X}
    (h : D.AttachesLeaf F x) : F.surplus = D.surplus + 1 := by
  obtain ⟨_, a, h⟩ := h
  simpa using h.surplus_eq.symm

/-- A TBR between two proper networks changes reticulation number by `+1`, `0`, or `−1`,
respectively for addition, relocation, or deletion.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, §2 (TBR). -/
theorem Step.surplus_eq {X : Type} {k : Kind} {N M : Network X} (h : Step k N M) :
    M.val.surplus = N.val.surplus + (match k with | .add => 1 | .move => 0 | .delete => -1) := by
  cases k with
  | add => exact attaches_surplus h
  | delete =>
    change M.val.surplus = N.val.surplus + (-1)
    have he := attaches_surplus h
    omega
  | move =>
    obtain ⟨_, _, (⟨hN, hM⟩ | ⟨_, hN, hM⟩)⟩ := h
    · rw [attaches_surplus hN, attaches_surplus hM, add_zero]
    · rw [attachesLeaf_surplus hN, attachesLeaf_surplus hM, add_zero]

/-- A sequence of `k` TBR moves between proper networks allows exactly the step kinds satisfying
`allowed`. Length zero identifies diagrams by a taxon-preserving multigraph isomorphism.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, §2 (sequences and distances). -/
inductive Sequence {X : Type} (allowed : Kind → Prop) : ℕ → Network X → Network X → Prop where
  | nil {N M} : N.val.Iso M.val → Sequence allowed 0 N M
  | cons {k i N M P} : allowed i → Step i N M → Sequence allowed k M P →
      Sequence allowed (k + 1) N P

/-- Along any allowed length-`k` TBR sequence the starting tier exceeds the ending tier by at
most `k`.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, Lemma 4.5, first sentence of the proof. -/
theorem Sequence.tier_bound {X : Type} {allowed : Kind → Prop} {k : ℕ} {N M : Network X}
    (h : Sequence allowed k N M) : N.val.surplus ≤ M.val.surplus + k := by
  induction h with
  | nil h => simp [h.surplus_eq]
  | @cons k i N M P _ step _ ih =>
    have hs := step.surplus_eq
    cases i <;> simp only at hs <;> omega

/-- If a length-`k` allowed TBR sequence loses exactly `k` tiers, its steps can all be taken as
deletions. This applies to arbitrary proper network endpoints, not only to tree endpoints.
Sources: Derived here from the one-tier bound in Janssen and Klawitter, arXiv:1906.04468v2,
Lemma 4.5. -/
theorem Sequence.deletions_of_tight {X : Type} {allowed : Kind → Prop} {k : ℕ}
    {N M : Network X} (h : Sequence allowed k N M) (tight : N.val.surplus = M.val.surplus + k) :
    Sequence (· = .delete) k N M := by
  induction h with
  | nil h => exact .nil h
  | @cons k i N M P _ step rest ih =>
    have hs := step.surplus_eq
    have hb := rest.tier_bound
    cases i <;> simp only at hs
    · omega
    · omega
    · exact .cons rfl step (ih (by omega))

private theorem Sequence.forget {X : Type} {allowed : Kind → Prop} {k : ℕ} {N M : Network X}
    (h : Sequence allowed k N M) : Sequence (fun _ => True) k N M := by
  induction h with
  | nil e => exact .nil e
  | cons _ s _ ih => exact .cons trivial s ih

/-- For proper networks on the same taxa the TBR distance is the minimum number of legal moves,
with infinity for endpoints that cannot be joined. Isomorphic presentations are at distance zero.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, §2 (sequences and distances). -/
noncomputable def distance {X : Type} (N M : Network X) : ℕ∞ := by
  classical
  exact if h : ∃ k, Sequence (fun _ => True) k N M then (Nat.find h : ℕ) else ⊤

/-- If proper networks on the same taxa differ by `r` tiers with `N` above `M`, their TBR
distance equals `r` if and only if there is a length-`r` sequence consisting solely of legal
edge deletions from `N` to `M`. For a tree `M` this is the distance–deletion equivalence.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, Lemma 4.5; the extension to arbitrary
endpoints of the specified tier difference follows from the same counting argument. -/
theorem distance_eq_iff_deletions {X : Type} {N M : Network X} {r : ℕ}
    (tiers : N.val.surplus = M.val.surplus + r) :
    distance N M = r ↔ Sequence (· = .delete) r N M := by
  classical
  unfold distance
  split
  next h =>
    rw [ENat.natCast_inj]
    constructor
    · rintro rfl
      exact (Nat.find_spec h).deletions_of_tight tiers
    · intro hd
      apply Nat.le_antisymm (Nat.find_min' h hd.forget)
      have hb := (Nat.find_spec h).tier_bound
      omega
  next h =>
    constructor
    · intro impossible
      exact (ENat.top_ne_natCast r impossible).elim
    · intro hd
      exact (h ⟨r, hd.forget⟩).elim

/-- A label-preserving subgraph embedding is an injection on vertices and one on edge identities
that preserve the taxa and the two unordered ends of every edge. Parallel edges are not collapsed.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, §2 (embedding). -/
def Diagram.SubgraphEmbedding {X : Type} (D F : Diagram X) : Prop :=
  ∃ (v : D.graph.Vertex ↪ F.graph.Vertex) (e : D.graph.Edge ↪ F.graph.Edge),
    (∀ x, v (D.label x) = F.label x) ∧ ∀ a,
      (v (D.graph.end₁ a) = F.graph.end₁ (e a) ∧ v (D.graph.end₂ a) = F.graph.end₂ (e a)) ∨
      (v (D.graph.end₁ a) = F.graph.end₂ (e a) ∧ v (D.graph.end₂ a) = F.graph.end₁ (e a))

/-- A proper network `N` displays a proper network `M` on the same taxa if a subdivision of
`M` embeds as a label-preserving subgraph of `N`. Subdivision may be repeated zero or more times.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, §2 (embedding and displaying). -/
def Displays {X : Type} (N M : Network X) : Prop :=
  ∃ D : Diagram X, Relation.ReflTransGen (fun F H : Diagram X => ∃ a, H = F.subdivide a)
    M.val D ∧ D.SubgraphEmbedding N.val

end Phylogenetics.UnrootedTBR
