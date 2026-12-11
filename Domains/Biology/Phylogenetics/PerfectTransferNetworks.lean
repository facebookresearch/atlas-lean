/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.RootedInducedConnectivity
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Perfect transfer networks

A single origin is defined by directed reachability *inside* the carriers of a character.
Loss is forbidden only on the specified support tree, not on all edges of the network.
The support tree includes the subdivision vertices; it is not the suppressed base tree.

The characterization concerns an individual labeling. The recognition criterion instead
constructs a labeling from one reachability witness per character; it gives no runtime bound.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.PerfectTransfer

open Relation

/-- A rooted, time-consistent tree-based network on vertices `V`: a finite DAG with a spanning
rooted support tree on the same leaves. Except for the singleton tree, the root has in/out
degrees `(0,2)` and each other vertex has degrees `(1,0)`, `(1,2)`, or `(2,1)`. Real times
strictly decrease on support edges and agree across the other (transfer) edges.

Sources: López Sánchez and Lafond, *Predicting horizontal gene transfers with perfect transfer
networks* (2024), Preliminaries, doi:10.1186/s13015-023-00242-2. -/
structure Network (V : Type*) where
  /-- The network has finitely many vertices. -/
  finite : Finite V
  /-- The full directed graph. -/
  graph : Digraph V
  /-- The edges of vertical descent on the same vertex set. -/
  support : Digraph V
  /-- The root of the support tree. -/
  root : V
  /-- Support edges belong to the network. -/
  support_le : support ≤ graph
  /-- The network has no directed cycle. -/
  acyclic : graph.IsAcyclic
  /-- The support edges form a tree rooted at `root`. -/
  tree : support.IsRootedTree root
  /-- Deleting transfer edges does not create new leaves. -/
  sameLeaves : ∀ v, (∀ w, ¬ support.Adj v w) ↔ (∀ w, ¬ graph.Adj v w)
  /-- The singleton network or the binary branching/reticulation degree conditions. -/
  binary : Subsingleton V ∨
    ((Nat.card {u // graph.Adj u root}, Nat.card {w // graph.Adj root w}) = (0, 2) ∧
      ∀ v, v ≠ root →
        (Nat.card {u // graph.Adj u v}, Nat.card {w // graph.Adj v w}) ∈
          ({(1, 0), (1, 2), (2, 1)} : Set (ℕ × ℕ)))
  /-- Contemporaneous transfer endpoints and strict temporal descent on support edges. -/
  timeConsistent : ∃ t : V → ℝ, (∀ u v, support.Adj u v → t v < t u) ∧
    ∀ u v, graph.Adj u v → ¬ support.Adj u v → t u = t v

namespace Network

variable {V C : Type*} (N : Network V)

/-- The leaves of `N` are the vertices with no outgoing network edge; this includes the sole
vertex of a singleton tree. They are also the leaves of the support tree.

Sources: López Sánchez and Lafond (2024), Preliminaries, doi:10.1186/s13015-023-00242-2. -/
def leaves : Set V := {v | ∀ w, ¬ N.graph.Adj v w}

/-- A labeling `l : V → Set C` explains the leaf data `σ` on `N` when it agrees with `σ` at
all leaves, never loses a character on a support edge, and each character has exactly one
carrier reaching all its carriers by paths in the carrier-induced digraph. For the source's
bijection from leaves to taxa, `σ` assigns to each leaf the character set of its taxon; the
same conditions also make sense for repeated leaf labels.

Sources: López Sánchez and Lafond (2024), Definition 1, doi:10.1186/s13015-023-00242-2. -/
def Explains (σ : N.leaves → Set C) (l : V → Set C) : Prop :=
  (∀ v : N.leaves, l v = σ v) ∧ (∀ u v, N.support.Adj u v → l u ⊆ l v) ∧
    ∀ c, ∃! a : {v | c ∈ l v}, ∀ v,
      ReflTransGen (N.graph.vertexInduced {w | c ∈ l w}).Adj a v

/-- For a finite, rooted, time-consistent tree-based network `N`, observed leaf data `σ` and
vertex labeling `l`, `l` explains `σ` exactly when its leaf labels are correct and, for every
character, (1) the carriers induce a weakly connected graph with exactly one source and
(2) either every vertex carries the character or the noncarriers induce a connected subgraph
of the support tree containing the root. Connectivity forgets edge direction; source degrees
are taken inside the carrier subgraph. No distinctness of the observed leaf labels is needed.

Sources: López Sánchez and Lafond (2024), Theorem 2 (Theorem 1 of arXiv:2312.02962v1),
doi:10.1186/s13015-023-00242-2. -/
theorem explains_iff (σ : N.leaves → Set C) (l : V → Set C) :
    N.Explains σ l ↔ (∀ v : N.leaves, l v = σ v) ∧ ∀ c,
      let s : Set V := {v | c ∈ l v}
      let H := N.graph.vertexInduced s
      ((SimpleGraph.fromRel H.Adj).Connected ∧ ∃! a, ∀ u, ¬ H.Adj u a) ∧
        (s = Set.univ ∨ N.root ∈ sᶜ ∧ (SimpleGraph.fromRel
          (N.support.vertexInduced sᶜ).Adj).Connected) := by
  let := N.finite
  constructor
  · rintro ⟨hσ, hLoss, hOrigin⟩
    refine ⟨hσ, fun c ↦ ⟨((N.acyclic.vertexInduced _).existsUnique_reachesAll_iff).1
      (hOrigin c), ?_⟩⟩
    have h := (N.tree.parentClosed_iff ({v | c ∈ l v}ᶜ : Set V)).1
      (fun u v e hv hu ↦ hv (hLoss u v e hu))
    simpa only [Set.compl_empty_iff] using h
  · rintro ⟨hσ, h⟩
    refine ⟨hσ, ?_, fun c ↦ ((N.acyclic.vertexInduced _).existsUnique_reachesAll_iff).2 (h c).1⟩
    intro u v e c hu
    by_contra hv
    have hc := (h c).2
    rw [← Set.compl_empty_iff] at hc
    exact ((N.tree.parentClosed_iff _).2 hc u v e hv) hu

/-- A vertex is admissible for `c` if every observed leaf below it along support edges carries
`c`; equivalently it is outside the forced-absence set of `N`, `σ` and `c`.

Sources: López Sánchez and Lafond (2024), definition of `F_c` before Lemma 5,
doi:10.1186/s13015-023-00242-2. -/
def admissible (σ : N.leaves → Set C) (c : C) : Set V :=
  {v | ∀ w : N.leaves, ReflTransGen N.support.Adj v w.val → c ∈ σ w}

private theorem admissible_leaf (σ : N.leaves → Set C) (c : C) (w : N.leaves) :
    w.val ∈ N.admissible σ c ↔ c ∈ σ w := by
  refine ⟨fun h ↦ h w .refl, fun hc z hz ↦ ?_⟩
  have he : z.val = w.val := (Relation.reflTransGen_iff_eq
    (fun a e ↦ w.property a (N.support_le e))).1 hz
  exact (Subtype.ext he : z = w) ▸ hc

private theorem path_in_cone {W : Type*} {H : Digraph W} {o x : W}
    (p : ReflTransGen H.Adj o x) : ReflTransGen
      (H.vertexInduced {y | ReflTransGen H.Adj o y}).Adj ⟨o, .refl⟩ ⟨x, p⟩ := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail e

/-- A finite, rooted, time-consistent tree-based network `N` admits a labeling explaining `σ`
if and only if for every character `c` some admissible vertex reaches every leaf carrying `c`
inside the admissible induced subgraph. Admissible vertices have no noncarrier leaf below them
in the support tree. The leaf data may repeat. Reachability includes a length-zero path.
This is a decision criterion, not a bound on the time taken to evaluate it.

Sources: López Sánchez and Lafond (2024), Lemma 5 (Lemma 2 of arXiv:2312.02962v1),
doi:10.1186/s13015-023-00242-2. -/
theorem exists_explains_iff (σ : N.leaves → Set C) :
    (∃ l, N.Explains σ l) ↔ ∀ c, ∃ o : N.admissible σ c,
      ∀ w : N.leaves, c ∈ σ w → ∃ hw : w.val ∈ N.admissible σ c,
        ReflTransGen (N.graph.vertexInduced (N.admissible σ c)).Adj o ⟨w.val, hw⟩ := by
  classical
  constructor
  · rintro ⟨l, hσ, hLoss, hOrigin⟩ c
    have monotone {u v : V} (p : ReflTransGen N.support.Adj u v) : l u ⊆ l v := by
      induction p with
      | refl => exact fun _ h ↦ h
      | tail _ e ih => exact ih.trans (hLoss _ _ e)
    have mem (x : {v | c ∈ l v}) : x.val ∈ N.admissible σ c := by
      intro w p
      rw [← hσ]
      exact monotone p x.property
    let inc (x : {v | c ∈ l v}) : N.admissible σ c := ⟨x.val, mem x⟩
    obtain ⟨a, ha, -⟩ := hOrigin c
    refine ⟨inc a, fun w hw ↦ ?_⟩
    let x : {v | c ∈ l v} := ⟨w.val, show c ∈ l w.val by rwa [hσ]⟩
    refine ⟨mem x, ?_⟩
    exact ReflTransGen.lift (p := (N.graph.vertexInduced (N.admissible σ c)).Adj)
      inc (fun _ _ e ↦ e) a x (ha x)
  · intro h
    choose o ho using h
    let H (c : C) := N.graph.vertexInduced (N.admissible σ c)
    let l (v : V) : Set C := {c | ∃ hv : v ∈ N.admissible σ c,
      ReflTransGen (H c).Adj (o c) ⟨v, hv⟩}
    refine ⟨l, ?_, ?_, ?_⟩
    · intro w
      ext c
      constructor
      · rintro ⟨hw, _⟩
        exact (N.admissible_leaf σ c w).1 hw
      · exact ho c w
    · rintro u v e c ⟨hu, p⟩
      have hv : v ∈ N.admissible σ c := fun w q ↦ hu w (q.head e)
      exact ⟨hv, p.tail (show (H c).Adj ⟨u, hu⟩ ⟨v, hv⟩ from N.support_le e)⟩
    · intro c
      let a : {v | c ∈ l v} := ⟨(o c).val, (o c).property, .refl⟩
      let inc (x : {w | ReflTransGen (H c).Adj (o c) w}) : {v | c ∈ l v} :=
        ⟨x.val.val, x.val.property, x.property⟩
      have ha (v : {v | c ∈ l v}) :
          ReflTransGen (N.graph.vertexInduced {w | c ∈ l w}).Adj a v := by
        obtain ⟨hv, p⟩ := v.property
        exact ReflTransGen.lift (p := (N.graph.vertexInduced {w | c ∈ l w}).Adj)
          inc (fun _ _ e ↦ e) _ _ (path_in_cone (H := H c) p)
      refine ⟨a, ha, fun b hb ↦ ?_⟩
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp (ha b) with he | hp
      · exact he
      · exact ((N.acyclic.vertexInduced _ a) (hp.trans_left (hb a))).elim

end Network

end Domains.Biology.Phylogenetics.PerfectTransfer
