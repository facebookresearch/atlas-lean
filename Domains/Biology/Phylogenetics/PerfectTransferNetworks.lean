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
  /-- The network has finitely many vertices.

Sources: López Sánchez and Lafond (2024), Preliminaries, doi:10.1186/s13015-023-00242-2. -/
  finite : Finite V
  /-- The network digraph, including support and transfer edges.

Sources: López Sánchez and Lafond (2024), Preliminaries, doi:10.1186/s13015-023-00242-2. -/
  graph : Digraph V
  /-- The spanning digraph of vertical descent on the same vertex set.

Sources: López Sánchez and Lafond (2024), Preliminaries, doi:10.1186/s13015-023-00242-2. -/
  support : Digraph V
  /-- The root of the support tree.

Sources: López Sánchez and Lafond (2024), Preliminaries, doi:10.1186/s13015-023-00242-2. -/
  root : V
  /-- Every support edge is a network edge.

Sources: López Sánchez and Lafond (2024), Preliminaries, doi:10.1186/s13015-023-00242-2. -/
  support_le : support ≤ graph
  /-- The network has no directed cycle.

Sources: López Sánchez and Lafond (2024), Preliminaries, doi:10.1186/s13015-023-00242-2. -/
  acyclic : graph.IsAcyclic
  /-- The support edges form a tree rooted at `root`.

Sources: López Sánchez and Lafond (2024), Preliminaries, doi:10.1186/s13015-023-00242-2. -/
  tree : support.IsRootedTree root
  /-- A vertex is a sink of the support tree precisely when it is a sink of the network.

Sources: López Sánchez and Lafond (2024), Preliminaries, doi:10.1186/s13015-023-00242-2. -/
  sameLeaves : ∀ v, (∀ w, ¬ support.Adj v w) ↔ (∀ w, ¬ graph.Adj v w)
  /-- There is just one vertex, or the root has in/out degree `(0,2)` and every other vertex
  has degree `(1,0)`, `(1,2)`, or `(2,1)` in the full network.

Sources: López Sánchez and Lafond (2024), Preliminaries, doi:10.1186/s13015-023-00242-2. -/
  binary : Subsingleton V ∨
    ((Nat.card {u // graph.Adj u root}, Nat.card {w // graph.Adj root w}) = (0, 2) ∧
      ∀ v, v ≠ root →
        (Nat.card {u // graph.Adj u v}, Nat.card {w // graph.Adj v w}) ∈
          ({(1, 0), (1, 2), (2, 1)} : Set (ℕ × ℕ)))
  /-- Real vertex times exist which strictly decrease along each support edge and are equal at
  the endpoints of every network edge outside the support tree.

Sources: López Sánchez and Lafond (2024), Preliminaries, doi:10.1186/s13015-023-00242-2. -/
  timeConsistent : ∃ t : V → ℝ, (∀ u v, support.Adj u v → t v < t u) ∧
    ∀ u v, graph.Adj u v → ¬ support.Adj u v → t u = t v

namespace Network

/-- The leaves of `N` are the vertices with no outgoing network edge; this includes the sole
vertex of a singleton tree. They are also the leaves of the support tree.

Sources: López Sánchez and Lafond (2024), Preliminaries, doi:10.1186/s13015-023-00242-2. -/
def leaves {V : Type*} (N : Network V) : Set V := {v | ∀ w, ¬ N.graph.Adj v w}

/-- A labeling `l : V → Set C` explains the leaf data `σ` on `N` when it agrees with `σ` at
all leaves, never loses a character on a support edge, and each character has exactly one
carrier reaching all its carriers by paths in the carrier-induced digraph. For the source's
bijection from leaves to taxa, `σ` assigns to each leaf the character set of its taxon; the
same conditions also make sense for repeated leaf labels.

Sources: López Sánchez and Lafond (2024), Definition 1, doi:10.1186/s13015-023-00242-2. -/
def Explains {V C : Type*} (N : Network V) (σ : N.leaves → Set C) (l : V → Set C) : Prop :=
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
theorem explains_iff {V C : Type*} (N : Network V) (σ : N.leaves → Set C) (l : V → Set C) :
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
def admissible {V C : Type*} (N : Network V) (σ : N.leaves → Set C) (c : C) : Set V :=
  {v | ∀ w : N.leaves, ReflTransGen N.support.Adj v w.val → c ∈ σ w}

private theorem admissible_leaf {V C : Type*} (N : Network V) (σ : N.leaves → Set C)
    (c : C) (w : N.leaves) :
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
This is a logical characterization. An algorithmic reading requires finite, effectively
represented inputs; the theorem gives no runtime bound.

Sources: López Sánchez and Lafond (2024), Lemma 5 (Lemma 2 of arXiv:2312.02962v1),
doi:10.1186/s13015-023-00242-2. -/
theorem exists_explains_iff {V C : Type*} (N : Network V) (σ : N.leaves → Set C) :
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

private theorem leaf_below {V : Type*} (N : Network V) (v : V) :
    ∃ w : N.leaves, ReflTransGen N.support.Adj v w.val := by
  let := N.finite
  have hrev : (Digraph.mk (Function.swap N.support.Adj)).IsAcyclic :=
    fun x hx ↦ N.tree.1 x (Relation.transGen_swap.mp hx)
  induction v using (Digraph.isAcyclic_iff_wellFounded.1 hrev).induction with
  | h v ih =>
    by_cases hv : ∃ w, N.support.Adj v w
    · obtain ⟨u, e⟩ := hv
      obtain ⟨w, h⟩ := ih u e
      exact ⟨w, h.head e⟩
    · exact ⟨⟨v, (N.sameLeaves v).1 (fun w e ↦ hv ⟨w, e⟩)⟩, .refl⟩

/-- On the support tree of `N`, the Fitch first appearances of `c` for observed leaf data `σ`
are the admissible vertices with no admissible support parent. Admissibility means every leaf
below the vertex carries `c`. In particular the root counts exactly when all leaves carry `c`.

Sources: López Sánchez and Lafond (2024), Definitions 7 and 11 and Proposition 12,
doi:10.1186/s13015-023-00242-2; the no-parent convention includes a root appearance. -/
def firstAppearances {V C : Type*} (N : Network V) (σ : N.leaves → Set C) (c : C) : Set V :=
  {v | v ∈ N.admissible σ c ∧ ∀ u, N.support.Adj u v → u ∉ N.admissible σ c}

/-- For a finite, rooted, time-consistent tree-based network `N` admitting a labeling explaining
its leaf data `σ`, each character `c` requires at least the number of its Fitch first appearances
on the **support tree**, minus one, in transfer edges of `N`. Subtraction is in `ℕ`.

Sources: López Sánchez and Lafond (2024), Proposition 12, first bound,
doi:10.1186/s13015-023-00242-2. The count here is on the unsuppressed support tree. -/
theorem firstAppearances_sub_one_le_transfers {V C : Type*} (N : Network V)
    (σ : N.leaves → Set C) (h : ∃ l, N.Explains σ l) (c : C) :
    Nat.card (N.firstAppearances σ c) - 1 ≤
      Nat.card {e : V × V // N.graph.Adj e.1 e.2 ∧ ¬ N.support.Adj e.1 e.2} := by
  classical
  let := N.finite
  let A := N.admissible σ c
  let F := N.support.vertexInduced A
  let G := N.graph.vertexInduced A
  have closed {u v : V} (e : N.support.Adj u v) (hu : u ∈ A) : v ∈ A :=
    fun w p ↦ hu w (p.head e)
  have inside {u v : V} (p : ReflTransGen N.support.Adj u v) : ∀ hu : u ∈ A,
      ∃ hv : v ∈ A, ReflTransGen F.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
    induction p with
    | refl => exact fun hu ↦ ⟨hu, .refl⟩
    | tail _ e ih =>
      intro hu
      obtain ⟨hw, p⟩ := ih hu
      exact ⟨closed e hw, p.tail e⟩
  have parent (u v w : A) (eu : F.Adj u w) (ev : F.Adj v w) : u = v := by
    have hn : w.val ≠ N.root := fun he ↦ N.tree.2.1 u.val (he ▸ eu)
    exact Subtype.ext ((N.tree.2.2.1 w.val hn).unique eu ev)
  obtain ⟨o, allLeaves⟩ := (N.exists_explains_iff σ).1 h c
  have cover (a : A) : ∃ x, ReflTransGen F.Adj a x ∧ ReflTransGen G.Adj o x := by
    obtain ⟨w, p⟩ := N.leaf_below a.val
    obtain ⟨hw, q⟩ := inside p a.property
    obtain ⟨_, t⟩ := allLeaves w (a.property w p)
    exact ⟨⟨w.val, hw⟩, q, t⟩
  have bound := (N.tree.1.vertexInduced A).card_sources_le_extraEdges_add_one
    parent o (fun a _ ↦ cover a)
  let src (a : N.firstAppearances σ c) : {w : A // ∀ u, ¬ F.Adj u w} :=
    ⟨⟨a.val, a.property.1⟩, fun u e ↦ a.property.2 u.val e u.property⟩
  have inj : Function.Injective src := fun _ _ he ↦ Subtype.ext
    (congrArg (fun a : {w : A // ∀ u, ¬ F.Adj u w} ↦ a.val.val) he)
  let emb (e : {uv : A × A // G.Adj uv.1 uv.2 ∧ ¬ F.Adj uv.1 uv.2}) :
      {uv : V × V // N.graph.Adj uv.1 uv.2 ∧ ¬ N.support.Adj uv.1 uv.2} :=
    ⟨(e.val.1.val, e.val.2.val), e.property⟩
  have injE : Function.Injective emb := by
    intro a b he
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (congrArg (fun x ↦ x.val.1) he))
      (Subtype.ext (congrArg (fun x ↦ x.val.2) he))
  have hA := Nat.card_le_card_of_injective src inj
  have hE := Nat.card_le_card_of_injective emb injE
  have : Nat.card (N.firstAppearances σ c) ≤
      Nat.card {e : V × V // N.graph.Adj e.1 e.2 ∧ ¬ N.support.Adj e.1 e.2} + 1 :=
    hA.trans (bound.trans (Nat.add_le_add_right hE 1))
  omega

private def cherry : Digraph (Fin 3) := ⟨fun x y ↦ x = 0 ∧ y ≠ 0⟩

private instance (x y : Fin 3) : Decidable (cherry.Adj x y) :=
  inferInstanceAs (Decidable (x = 0 ∧ y ≠ 0))

private theorem cherry_tree : cherry.IsRootedTree 0 := by
  apply Digraph.isRootedTree_iff.2
  refine ⟨fun _ h ↦ h.2 rfl, fun v hv ↦ ⟨0, ⟨rfl, hv⟩, fun _ h ↦ h.1⟩, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst v
    exact .refl
  · exact .single ⟨rfl, hv⟩

private def cherryNetwork : Network (Fin 3) where
  finite := inferInstance
  graph := cherry
  support := cherry
  root := 0
  support_le := le_rfl
  acyclic := cherry_tree.1
  tree := cherry_tree
  sameLeaves _ := Iff.rfl
  binary := by
    right
    simp only [Nat.card_eq_fintype_card]
    decide
  timeConsistent := by
    refine ⟨fun v ↦ if v = 0 then 1 else 0, fun x y h ↦ ?_, fun _ _ h hn ↦ (hn h).elim⟩
    simp [h.1, h.2]

private def cherryLabels (v : Fin 3) : Set Bool := {c | c = false ∨ v = 2}

private def cherryData (w : cherryNetwork.leaves) : Set Bool := cherryLabels w.val

private theorem explains_cherry : cherryNetwork.Explains cherryData cherryLabels := by
  refine ⟨fun _ ↦ rfl, fun _ _ h _ hc ↦ ?_, ?_⟩
  · rcases hc with h₁ | h₂
    · exact Or.inl h₁
    · have hf : (0 : Fin 3) = 2 := h.1.symm.trans h₂
      exact (by decide : (0 : Fin 3) ≠ 2) hf |>.elim
  · intro c
    cases c with
    | false =>
      let a : {v | false ∈ cherryLabels v} := ⟨0, Or.inl rfl⟩
      refine ⟨a, fun v ↦ ?_, fun b hb ↦ ?_⟩
      · by_cases hv : v.val = 0
        · exact (Subtype.ext hv : v = a) ▸ ReflTransGen.refl
        · exact .single ⟨rfl, hv⟩
      · rcases (hb a).cases_tail with he | ⟨_, -, e⟩
        · exact he.symm
        · exact (e.2 rfl).elim
    | true =>
      let a : {v | true ∈ cherryLabels v} := ⟨2, Or.inr rfl⟩
      have only (v : {v | true ∈ cherryLabels v}) : v = a :=
        Subtype.ext (v.property.resolve_left (by decide))
      exact ⟨a, fun v ↦ only v ▸ ReflTransGen.refl, fun b _ ↦ only b⟩

/-- On the tree with edges `0 → 1` and `0 → 2`, leaf `1` carries only the character `false`
while leaf `2` carries both Boolean characters. A perfect transfer network labeling explains
these observations. No labeling of the same tree can match them, have an empty root label,
and gain each character on at most one tree edge: `false` must be gained on both.
This contradicts universal inclusion in ancestral recombination graphs under the stated
all-zero-root and single-gain rules, regardless of the crossover bound.

Sources: López Sánchez and Lafond (2024), Definition 1 and Proposition 3(3),
doi:10.1186/s13015-023-00242-2. The counterexample is derived here using the ARG labeling
rules preceding Proposition 3. -/
theorem exists_twoLeafTree_explains_not_zeroRoot_singleGain :
    ∃ (N : Network (Fin 3)) (σ : N.leaves → Set Bool),
      N.root = 0 ∧ (∀ u v, N.graph.Adj u v ↔ u = 0 ∧ v ≠ 0) ∧ N.support = N.graph ∧
      (∀ w : N.leaves, σ w = {c | c = false ∨ w.val = 2}) ∧ (∃ l, N.Explains σ l) ∧
      ¬ ∃ f : Fin 3 → Set Bool, f N.root = ∅ ∧ (∀ w : N.leaves, f w.val = σ w) ∧
        ∀ c : Bool, ({e : Fin 3 × Fin 3 | N.support.Adj e.1 e.2 ∧ c ∉ f e.1 ∧ c ∈ f e.2} :
          Set (Fin 3 × Fin 3)).Subsingleton := by
  refine ⟨cherryNetwork, cherryData, rfl, fun _ _ ↦ Iff.rfl, rfl, fun _ ↦ rfl,
    ⟨cherryLabels, explains_cherry⟩, ?_⟩
  rintro ⟨f, zero, observed, single⟩
  change f 0 = ∅ at zero
  have gain (v : Fin 3) (hv : v ≠ 0) : false ∈ f v := by
    let w : cherryNetwork.leaves := ⟨v, fun _ e ↦ hv e.1⟩
    change false ∈ f w.val
    rw [observed w]
    exact Or.inl rfl
  have h0 : false ∉ f 0 := by simp [zero]
  have h : ((0, 1) : Fin 3 × Fin 3) = (0, 2) :=
    single false ⟨⟨rfl, by decide⟩, h0, gain 1 (by decide)⟩
      ⟨⟨rfl, by decide⟩, h0, gain 2 (by decide)⟩
  exact (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.snd h)

end Network

end Domains.Biology.Phylogenetics.PerfectTransfer
