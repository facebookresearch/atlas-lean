/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Finset.Sort
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Lattice.Nat

/-!
# Competition numbers of triangle-free graphs

Two distinct predators compete if they share an out-neighbor. An acyclic realization is
allowed extra vertices, but those vertices must be isolated in the competition graph, not
merely outside the specified induced subgraph.
-/
namespace SimpleGraph.Competition
open Finset Relation
variable {V : Type*} {G : SimpleGraph V}

/-- **The competition graph of a digraph.** Keep the same vertices and join
distinct vertices exactly when their sets of out-neighbors intersect.

Source: S.-R. Kim, J. Y. Lee, B. Park and Y. Sano, [*The competition number of a graph and the dimension of its hole space*, §1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1). -/
@[expose] public def graph (D : Digraph V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ z, D.Adj a z ∧ D.Adj b z
  symm := ⟨fun _ _ ⟨ne, z, a, b⟩ => ⟨ne.symm, z, b, a⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Add exactly the specified isolated vertices.** Left labels retain the graph's
adjacencies; no edge is incident to a new right label.

Source: Kim, Lee, Park and Sano, [§1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1), definition of the competition number. -/
@[expose] public def padded (G : SimpleGraph V) (k : ℕ) : SimpleGraph (V ⊕ Fin k) := G.map Sum.inl

private lemma pad_left {k : ℕ} {a b : V} : (padded G k).Adj (.inl a) (.inl b) ↔ G.Adj a b :=
    map_adj_apply (f := ⟨Sum.inl, Sum.inl_injective⟩)

private lemma pad_right {k : ℕ} (i : Fin k) (x : V ⊕ Fin k) : ¬(padded G k).Adj (.inr i) x := by
  rintro ⟨_, _, _, _, h, _⟩; cases h

/-- **Realizability with a given isolate budget.** There is a digraph on the
original vertices plus exactly `k` new ones, with no nonempty directed walk back to its
start, whose entire competition graph is the padded graph.

Source: Kim, Lee, Park and Sano, [§1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1). -/
@[expose] public def Realizes (G : SimpleGraph V) (k : ℕ) : Prop := ∃ D : Digraph
    (V ⊕ Fin k), D.IsAcyclic ∧ graph D = padded G k

/-- **Competition number.** The least `k` such that `Realizes G k` holds, that is, the minimum
number of extra isolated vertices in an acyclic realization. It is `0` when no such `k` exists.

Source: Kim, Lee, Park and Sano, [§1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1), Roberts's definition. -/
public noncomputable def number (G : SimpleGraph V) : ℕ := sInf {k | Realizes G k}

private lemma acyclic {W : Type*} {D : W → W → Prop} (r : W → ℕ) (h : ∀
    {x y}, D x y → r x < r y) : ∀ x, ¬TransGen D x x := by
  have up {x y} (p : TransGen D x y) : r x < r y := by
    induction p with
    | single e => exact h e
    | tail _ e ih => exact ih.trans (h e)
  exact fun x p => (lt_irrefl (r x)) (up p)

-- A rank higher than both endpoints certifies that all arcs run forward; a target can be an
-- original vertex, provided the order permits it.
/-- **Build a realization by assigning prey to edges.** If distinct edges of $G$ receive
distinct targets among the original vertices and $k$ new vertices, and natural-number ranks $r$
put each target above both endpoints of its edge, then $G$ is realized with $k$ new isolated
vertices.

Source: derived edge-by-edge construction for the definition in Kim, Lee, Park and Sano, [§1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1). -/
public theorem of_edge_targets {k : ℕ} (t : G.edgeSet ↪ V ⊕ Fin k) (r : V ⊕ Fin k → ℕ) (later :
    ∀ (e : G.edgeSet) (x : V), x ∈ e.val → r (.inl x) < r (t e)) : Realizes G k := by
  let D : (V ⊕ Fin k) → (V ⊕ Fin k) → Prop := fun v z => ∃ (e : G.edgeSet) (x : V), v=.inl x ∧
    x ∈ e.val ∧ z = t e
  refine ⟨⟨D⟩, acyclic r (by rintro _ _ ⟨e, x, rfl, h, rfl⟩; exact later e x h), ?_⟩
  ext a b; constructor
  · rintro ⟨ne, z, ⟨e, x, rfl, hx, rfl⟩, f, y, rfl, hy, eq⟩
    have same := t.injective eq
    subst f
    apply pad_left.mpr
    have n : x ≠ y := fun h => ne (congrArg Sum.inl h)
    change s(x, y) ∈ G.edgeSet; rw [← (Sym2.mem_and_mem_iff n).mp ⟨hx, hy⟩]; exact e.property
  · intro h; cases a with
    | inr i => exact (pad_right i _ h).elim
    | inl x => cases b with
      | inr i => exact (pad_right i _ h.symm).elim
      | inl y =>
        have edge := pad_left.mp h; let e : G.edgeSet := ⟨s(x, y), edge⟩
        exact ⟨h.ne, t e, ⟨e, x, rfl, Sym2.mem_iff.mpr (Or.inl rfl), rfl⟩, e, y, rfl,
          Sym2.mem_iff.mpr (Or.inr rfl), rfl⟩

-- Give each edge a fresh common prey with no outgoing arc.
/-- **A finite budget always suffices.** A finite graph is realized with as many new isolated
vertices as it has edges.

Source: Kim, Lee, Park and Sano, [§1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1), existence of an acyclic realization. -/
public theorem fresh [Finite V] (G : SimpleGraph V) : Realizes G G.edgeSet.ncard := by
  let e := Finite.equivFin G.edgeSet
  let t : G.edgeSet ↪ V ⊕ Fin G.edgeSet.ncard := ⟨fun i => .inr (e i), fun i j h => e.injective
    (Sum.inr.inj h)⟩
  exact of_edge_targets t (Sum.elim (fun _ => 0) (fun _ => 1)) (fun _ _ _ => Nat.zero_lt_one)

/-- **The minimum is attained.** A finite graph $G$ is realized with `number G` new isolated
vertices.

Source: Kim, Lee, Park and Sano, [§1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1). -/
public theorem realizes_number [Finite V] (G : SimpleGraph V) : Realizes G (number G) :=
    Nat.sInf_mem (s := {k | Realizes G k}) ⟨_, fresh G⟩

/-- **Minimality of the competition number.** Every acyclic realization with `k` additional
isolates gives an upper bound of `k` for the competition number.

Source: Kim, Lee, Park and Sano, [§1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1). -/
public theorem number_le {k : ℕ} (h : Realizes G k) : number G ≤ k := Nat.sInf_le h

private lemma order_by {W : Type*} [Finite W] (r : W → ℕ) : ∃ e : W ≃ Fin
    (Nat.card W), ∀ ⦃x y⦄, r x < r y → e x < e y := by
  classical
  let _ := Fintype.ofFinite W
  let key (x : W) : ℕ ×ₗ Fin (Nat.card W) := (r x, Finite.equivFin W x)
  let _ : LinearOrder W := LinearOrder.lift' key (fun x y h => (Finite.equivFin W).injective
    (congrArg (fun p => (ofLex p).2) h))
  let ord := Fintype.orderIsoFinOfCardEq W (Nat.card_eq_fintype_card.symm)
  refine ⟨ord.symm.toEquiv, fun x y h => ord.symm.strictMono ?_⟩; exact Prod.Lex.left _ _ h

/-- **Edge clique cover.** The family consists of cliques of the original graph and every
edge has both endpoints in some member. Isolated vertices do not need to be covered.

Source: clique-cover consequence of the common-prey definition in Kim, Lee, Park and Sano, [§1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1). -/
@[expose] public def Covers (G : SimpleGraph V) (C : Finset (Finset V)) : Prop :=
    (∀ s ∈ C, G.IsClique (s : Set V)) ∧ ∀ ⦃x y⦄, G.Adj x y → ∃ s ∈ C, x ∈ s ∧ y ∈ s

-- The first two vertices in a topological ordering have at most one predecessor each.
/-- **A realization gives a small edge clique cover.** If a finite graph on $n\ge2$ vertices is
realized with `k` new isolated vertices, it has an edge clique cover $C$ with
$|C|+2\le n+k$.

Source: derived from the acyclic realization in Kim, Lee, Park and Sano, [§1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1). -/
public theorem cover_of_realizes [Finite V] [Nontrivial V] {k : ℕ} (ok : Realizes G k) : ∃ C :
    Finset (Finset V), Covers G C ∧ C.card + 2 ≤ Nat.card V + k := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨D, no, eq⟩ := ok; obtain ⟨o, ho⟩ := no.exists_isTopologicalOrder
  have size : Nat.card (V ⊕ Fin k) = Nat.card V + k := by simp
  have two : 2 ≤ Nat.card (V ⊕ Fin k) := by
    rw [size]; have h := Fintype.one_lt_card (α := V); rw [Nat.card_eq_fintype_card]; omega
  have bound : 2 ≤ Fintype.card (V ⊕ Fin k) := by simpa only [Nat.card_eq_fintype_card] using two
  let a := o.symm ⟨0, by omega⟩; let b := o.symm ⟨1, by omega⟩
  have ab : a ≠ b := by
    intro h; exact (by decide : ¬(0:ℕ) = 1) (congrArg Fin.val (o.symm.injective h))
  let U : Finset (V ⊕ Fin k) := (univ.erase a).erase b
  let pred (z : (V ⊕ Fin k)) := univ.filter fun x : V => D.Adj (.inl x) z
  refine ⟨U.image pred, ⟨?_, ?_⟩, ?_⟩
  · intro s hs; obtain ⟨z, _, rfl⟩ := mem_image.mp hs; intro x hx y hy ne
    apply (pad_left (k := k)).mp
    rw [← eq]; exact ⟨fun e => ne (Sum.inl.inj e), z, (mem_filter.mp hx).2, (mem_filter.mp hy).2⟩
  · intro x y xy; have h := (pad_left (k := k)).mpr xy; rw [← eq] at h; obtain ⟨ne, z, xz, yz⟩ := h
    have lx := ho xz
    have ly := ho yz
    have diff : (o (.inl x)).val ≠ (o (.inl y)).val := fun h => ne (o.injective (Fin.ext h))
    have high : 2 ≤ (o z).val := by
      change (o (.inl x)).val < (o z).val at lx; change (o (.inl y)).val < (o z).val at ly; omega
    have uz : z ∈ U := by
      apply mem_erase.mpr
      refine ⟨?_, mem_erase.mpr ⟨?_, mem_univ _⟩⟩ <;> rintro rfl <;> simp [a, b] at high
    exact ⟨_, mem_image_of_mem _ uz, mem_filter.mpr ⟨mem_univ _, xz⟩, mem_filter.mpr ⟨mem_univ _,
      yz⟩⟩
  · have ub : b ∈ (univ : Finset (V ⊕ Fin k)).erase a := mem_erase.mpr ⟨ab.symm, mem_univ _⟩
    have cnt : U.card = Nat.card (V ⊕ Fin k) - 2 := by
      simp only [U, card_erase_of_mem ub, card_erase_of_mem (mem_univ a), card_univ,
        Nat.card_eq_fintype_card]
      omega
    have le := card_image_le (s := U) (f := pred); omega

/-- **Edge clique covers of triangle-free graphs.** Any edge clique cover of a
triangle-free graph has at least as many members as the graph has edges.

Source: derived here, for the formula used in Kim, Lee, Park and Sano, [Proposition 1, p. 3](https://arxiv.org/pdf/1103.1028v2#page=3). -/
public theorem edges_le_cover (free : G.CliqueFree 3) {C : Finset (Finset V)} (h :
    Covers G C) : G.edgeSet.ncard ≤ C.card := by
  classical
  have inside (e : G.edgeSet) : ∃ s ∈ C, e.val.toFinset ⊆ s := by
    obtain ⟨⟨a, b⟩, ab⟩ := e
    obtain ⟨s, hs, as, bs⟩ := h.2 (show G.Adj a b from ab)
    exact ⟨s, hs, by simpa [Sym2.toFinset_mk_eq, Finset.insert_subset_iff] using And.intro as bs⟩
  have mem (e : G.edgeSet) : e.val.toFinset ∈ C := by
    obtain ⟨s, hs, sub⟩ := inside e; have bound : s.card ≤ 2 := by
      by_contra! big; exact (free.mono (by omega : 3 ≤ s.card)) s ⟨h.1 s hs, rfl⟩
    have size : e.val.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag _
      (G.not_isDiag_of_mem_edgeSet e.property)
    rwa [Finset.eq_of_subset_of_card_le sub (by omega)]
  let f (e : G.edgeSet) : C := ⟨e.val.toFinset, mem e⟩
  have inject : Function.Injective f := by
    intro x y eq; apply Subtype.ext; apply Sym2.ext; intro a
    have same : x.val.toFinset = y.val.toFinset := congrArg Subtype.val eq
    simpa only [← Sym2.mem_toFinset] using (show a ∈ x.val.toFinset ↔
      a ∈ y.val.toFinset by rw [same])
  simpa using Nat.card_le_card_of_injective f inject

-- Each reserved vertex serves as the prey of its edge; all remaining edges get fresh prey.
/-- **Recycle distinct original vertices as prey.** Let $G$ have finitely many edges and let
$o$ rank the vertices. Suppose distinct edges $e_i$ and distinct vertices $s_i$, indexed by
$i\in I$, are such that both endpoints of $e_i$ have smaller rank under $o$ than $s_i$. Then $G$
is realized with $|E(G)|-|I|$ new isolated vertices.

Source: derived construction for the connected-graph bound underlying Kim, Lee, Park and Sano, [Proposition 1, p. 3](https://arxiv.org/pdf/1103.1028v2#page=3). -/
public theorem recycle [Finite G.edgeSet] {I : Type*} {n : ℕ} (o : V → Fin n) (edge :
    I ↪ G.edgeSet) (slot : I ↪ V) (up : ∀ (i : I) (v : V), v ∈ (edge i).val →
      o v < o (slot i)) : Realizes G (G.edgeSet.ncard - Nat.card I) := by
  classical
  -- The complement of the reserved edges indexes exactly the new labels.
  let S : Set G.edgeSet := Set.range edge
  have card : Nat.card (Sᶜ : Set G.edgeSet) = G.edgeSet.ncard - Nat.card I := by
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_range_of_injective edge.injective]; rfl
  let idx := Finite.equivFinOfCardEq card
  let t (e : G.edgeSet) : V ⊕ Fin (G.edgeSet.ncard - Nat.card I) :=
    if h : e ∈ S then .inl (slot h.choose) else .inr (idx ⟨e, h⟩)
  have inject : Function.Injective t := by
    intro e f eq; unfold t at eq; split at eq <;> split at eq
    · rename_i a b
      exact a.choose_spec.symm.trans ((congrArg edge (slot.injective
        (Sum.inl.inj eq))).trans b.choose_spec)
    · cases eq
    · cases eq
    · exact congrArg Subtype.val (idx.injective (Sum.inr.inj eq))
  apply of_edge_targets ⟨t, inject⟩ (Sum.elim (fun x => (o x).val) (fun _ => n))
  intro e x hx; dsimp only [Function.Embedding.coeFn_mk, t]; split
  · rename_i h; exact up h.choose x (h.choose_spec.symm ▸ hx)
  · exact (o x).isLt

private lemma growing [Finite V] (conn : G.Connected) :
    ∃ o : V ≃ Fin (Nat.card V), ∀ x, 0 < (o x).val → ∃ y, G.Adj x y ∧ o y < o x := by
  obtain ⟨root⟩ := conn.nonempty; obtain ⟨o, sort⟩ := order_by (fun x => G.dist x root)
  have pos := Finite.card_pos (α := V) (h := ⟨root⟩)
  let z := o.symm ⟨0, pos⟩; have first : z = root := by
    by_contra h
    have d := conn.pos_dist_of_ne h
    have lt := sort (x := root) (y := z) (by simpa using d)
    change (o root).val < (o z).val at lt; simp [z] at lt
  refine ⟨o, fun x hx => ?_⟩
  have ne : x ≠ root := by rintro rfl; rw [← first] at hx; simp [z] at hx
  obtain ⟨p, len⟩ := conn.exists_walk_length_eq_dist x root
  cases p with
  | nil => exact (ne rfl).elim
  | cons e p =>
    refine ⟨_, e, sort ?_⟩; rw [← len, Walk.length_cons]; exact Nat.lt_succ_of_le (G.dist_le p)

-- Order the vertices by distance from a root, use the next vertex as prey for each parent
-- edge except the last, and assign new prey to all other edges.
/-- **Connected graphs admit an acyclic realization with `m+2−n` isolates.** A finite connected
graph with $n\ge2$ vertices and $m$ edges is realized with $m+2-n$ new isolated vertices.

Source: direct construction for the upper side of the formula in Kim, Lee, Park and Sano, [proof of Proposition 1, p. 3](https://arxiv.org/pdf/1103.1028v2#page=3). -/
public theorem connected_realizes [Finite V] [Nontrivial V] (conn : G.Connected) : Realizes G
    (G.edgeSet.ncard + 2 - Nat.card V) := by
  classical
  let n := Nat.card V
  have large : 2 ≤ n := by
    let _ := Fintype.ofFinite V
    dsimp [n]; rw [Nat.card_eq_fintype_card]; have := Fintype.one_lt_card (α := V); omega
  obtain ⟨o, prev⟩ := growing conn
  -- The first vertex is the root; the last has no later original prey available.
  let child (i : Fin (n - 2)) := o.symm ⟨i.val + 1, by have := i.isLt; dsimp [n] at *; omega⟩
  let later (i : Fin (n - 2)) := o.symm ⟨i.val + 2, by have := i.isLt; dsimp [n] at *; omega⟩
  have cval (i) : (o (child i)).val = i.val + 1 := by simp [child]
  have lval (i) : (o (later i)).val = i.val + 2 := by simp [later]
  have earlier (i : Fin (n - 2)) := prev (child i) (by rw [cval]; omega)
  let parent (i) := (earlier i).choose
  have adj (i) : G.Adj (child i) (parent i) := (earlier i).choose_spec.1
  have before (i) : (o (parent i)).val < (o (child i)).val := (earlier i).choose_spec.2
  -- Different child-parent edges cannot coincide in the opposite orientation:
  -- each parent has smaller position than its child.
  let edge (i : Fin (n - 2)) : G.edgeSet := ⟨s(child i, parent i), adj i⟩
  have ci : Function.Injective child := by
    intro i j h
    apply Fin.ext
    have eq := congrArg (fun x => (o x).val) h; simpa only [cval, Nat.add_right_cancel_iff] using eq
  have ei : Function.Injective edge := by
    intro i j eq; have same : s(child i, parent i) = s(child j, parent j) := congrArg Subtype.val eq
    rcases Sym2.eq_iff.mp same with h | h
    · exact ci h.1
    · have a := before i; have b := before j; rw [h.1, h.2] at a; omega
  have li : Function.Injective later := by
    intro i j h
    apply Fin.ext
    have eq := congrArg (fun x => (o x).val) h; simpa only [lval, Nat.add_right_cancel_iff] using eq
  have up (i) (v : V) (mem : v ∈ (edge i).val) : o v < o (later i) := by
    change v ∈ s(child i, parent i) at mem
    have h := before i; rw [cval] at h
    rcases Sym2.mem_iff.mp mem with rfl | rfl
    · change (o (child i)).val < (o (later i)).val; rw [cval, lval]; omega
    · change (o (parent i)).val < (o (later i)).val; rw [lval]; omega
  have packed := recycle o ⟨edge, ei⟩ ⟨later, li⟩ up
  rw [Nat.card_fin] at packed; convert packed using 1; dsimp [n] at *; omega

/-- **Roberts's competition number of a connected triangle-free graph.** A finite connected
triangle-free graph with $n\ge2$ vertices and $m$ edges has competition number $m+2-n$.

Source: Kim, Lee, Park and Sano, [proof of Proposition 1, p. 3](https://arxiv.org/pdf/1103.1028v2#page=3), where the edge-minus-vertex formula is used explicitly. -/
public theorem roberts [Finite V] [Nontrivial V] (conn : G.Connected) (free : G.CliqueFree 3) :
    number G = G.edgeSet.ncard + 2 - Nat.card V := by
  refine le_antisymm (number_le (connected_realizes conn)) ?_
  obtain ⟨C, h, le⟩ := cover_of_realizes (realizes_number G); have := edges_le_cover free h; omega

/-- **Ordered prey-clique certificate.** A target carries a set of original vertices that
point to it. The supplied natural ranks must increase from every member to its target, and
two distinct original vertices share a target exactly on the edges of the input graph.

Source: ordered certificate derived from the common-prey definition in Kim, Lee, Park and Sano, [§1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1). -/
@[expose] public def Certifies (G : SimpleGraph V) {k : ℕ} (r : V ⊕ Fin k → ℕ) (p :
    V ⊕ Fin k → Finset V) : Prop := (∀ z, ∀ x ∈ p z, r (.inl x) < r z) ∧ ∀ x y, G.Adj x y ↔
      x ≠ y ∧ ∃ z, x ∈ p z ∧ y ∈ p z

-- New isolates never need outgoing arcs, and the certified incidences define an acyclic
-- relation on all labels.
/-- **Ordered prey cliques characterize realizability.** A finite graph $G$ is realized with
`k` new isolated vertices if and only if there are ranks `r` and prey sets `p` with
`Certifies G r p`.

Source: derived equivalence for the acyclic-digraph definition in Kim, Lee, Park and Sano, [§1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1). -/
public theorem realizes_iff_certificate [Finite V] {k : ℕ} : Realizes G k ↔ ∃ r p, Certifies G
    (k := k) r p := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  · rintro ⟨D, no, eq⟩; obtain ⟨o, up⟩ := no.exists_isTopologicalOrder
    let p (z : V ⊕ Fin k) := univ.filter (fun x : V => D.Adj (.inl x) z)
    refine ⟨fun z => (o z).val, p, fun z x hx => up (mem_filter.mp hx).2, ?_⟩
    intro x y
    rw [← (pad_left (k := k)), ← eq]; change ((Sum.inl x : V ⊕ Fin k) ≠ .inl y ∧ _) ↔ _; simp [p]
  · rintro ⟨r, p, up, edges⟩
    let D : (V ⊕ Fin k) → (V ⊕ Fin k) → Prop := fun v z => ∃ x : V, v=.inl x ∧ x ∈ p z
    refine ⟨⟨D⟩, acyclic r (by rintro _ z ⟨x, rfl, mem⟩; exact up z x mem), ?_⟩
    ext v w
    cases v <;> cases w <;> simp [graph, D, pad_left, pad_right, edges, adj_comm (G :=
      padded G k) (u := Sum.inl _) (v := Sum.inr _)]

/-- **Finite verification of a proposed competition realization.** Returns `true` exactly
when `Certifies G r p` holds: each member of every prey set `p z` has smaller rank than `z`,
and two vertices are adjacent in $G$ exactly when they are distinct and lie in a common prey
set.

Source: finite checker derived from Kim, Lee, Park and Sano, [§1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1). -/
@[expose] public def check [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} (r :
    V ⊕ Fin k → ℕ) (p : V ⊕ Fin k → Finset V) : Bool :=
      decide ((∀ z, ∀ x ∈ p z, r (.inl x) < r z) ∧ ∀ x y, G.Adj x y ↔ x ≠ y ∧ ∃ z, x ∈ p z ∧
        y ∈ p z)

/-- **Soundness and completeness of the certificate test.** For a finite graph $G$,
`check r p = true` if and only if `Certifies G r p`.

Source: finite verification for the realizations in Kim, Lee, Park and Sano, [§1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1). -/
public theorem check_iff [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} (r :
    V ⊕ Fin k → ℕ) (p : V ⊕ Fin k → Finset V) : check (G := G) r p = true ↔ Certifies G r p :=
      decide_eq_true_iff

/-- **The edge clique cover number.** The least size of a finite family of finite cliques
covering every edge (`Covers`); it is $0$ when no such family exists, for instance for a graph
with infinitely many edges.

Source: cover parameter for the common-prey definition in Kim, Lee, Park and Sano, [§1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1). -/
public noncomputable def coverNumber (G : SimpleGraph V) : ℕ := sInf {n | ∃ C : Finset
    (Finset V), Covers G C ∧ C.card = n}

private lemma has_cover [Finite V] (G : SimpleGraph V) : ∃ C : Finset (Finset V), Covers G C := by
  classical
  let _ := Fintype.ofFinite V; let C := (univ : Finset G.edgeSet).image (fun e => e.val.toFinset)
  refine ⟨C, ?_, ?_⟩
  · rintro s hs x hx y hy ne; obtain ⟨e, _, rfl⟩ := mem_image.mp hs
    change s(x, y) ∈ G.edgeSet
    rw [← (Sym2.mem_and_mem_iff ne).mp ⟨Sym2.mem_toFinset.mp hx, Sym2.mem_toFinset.mp hy⟩]
    exact e.property
  · intro x y xy
    let e : G.edgeSet := ⟨s(x, y), xy⟩
    exact ⟨e.val.toFinset, mem_image_of_mem _ (mem_univ e), by simp [e], by simp [e]⟩

-- A fresh prey per clique gives the upper bound.
/-- **Bounds by the edge clique cover number.** For a finite graph $G$ on $n\ge2$ vertices,
`coverNumber G + 2 ≤ n + number G` and `number G ≤ coverNumber G`.

Source: derived bounds from the competition-graph definition in Kim, Lee, Park and Sano, [§1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1). -/
public theorem cover_bounds [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    coverNumber G + 2 ≤ Nat.card V + number G ∧ number G ≤ coverNumber G := by
  classical
  obtain ⟨C, h, lo⟩ := cover_of_realizes (realizes_number G)
  have cmin : coverNumber G ≤ C.card := Nat.sInf_le (show ∃ s, Covers G s ∧ s.card = C.card from
    ⟨C, h, rfl⟩)
  refine ⟨by omega, number_le ?_⟩
  obtain ⟨B, hB⟩ := has_cover G
  obtain ⟨A, hA, num⟩ := Nat.sInf_mem (s := {n | ∃ s, Covers G s ∧ s.card = n}) ⟨B.card, B, hB, rfl⟩
  let e : A ≃ Fin (coverNumber G) := Finite.equivFinOfCardEq (by simpa [coverNumber] using num)
  let p : V ⊕ Fin (coverNumber G) → Finset V := Sum.elim (fun _ => ∅) (fun j => (e.symm j).val)
  apply realizes_iff_certificate.mpr; refine ⟨Sum.elim (fun _ => 0) (fun _ => 1), p, ?_, ?_⟩
  · rintro (v | i) x mem
    · exact (notMem_empty x mem).elim
    · exact Nat.zero_lt_one
  · intro x y; constructor
    · intro xy
      obtain ⟨s, hs, hx, hy⟩ := hA.2 xy
      refine ⟨xy.ne, .inr (e ⟨s, hs⟩), ?_⟩; simpa [p] using And.intro hx hy
    · rintro ⟨ne, (v | j), hx, hy⟩
      · exact (notMem_empty x hx).elim
      · exact hA.1 _ (e.symm j).property hx hy ne

-- A last vertex of a finite acyclic digraph has no outgoing arc, so it is isolated in the
-- competition graph.
/-- **A finite graph without isolated vertices needs a new vertex.** If $G$ is a finite graph
with at least one vertex and every vertex has a neighbor, its competition number is positive.

Source: sink consequence of the acyclic realization definition in Kim, Lee, Park and Sano, [§1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1). -/
public theorem positive [Finite V] [Nonempty V] (full : ∀ x, ∃ y, G.Adj x y) : 0 < number G := by
  classical
  let _ := Fintype.ofFinite V
  by_contra! bad
  have z : number G = 0 := by omega
  have ok := realizes_number G; rw [z] at ok
  obtain ⟨r, p, up, edges⟩ := realizes_iff_certificate.mp ok
  obtain ⟨x, _, largest⟩ := exists_max_image univ (fun x => r (.inl x)) univ_nonempty
  obtain ⟨y, xy⟩ := full x; obtain ⟨_, (v | i), hx, _⟩ := (edges x y).mp xy
  · exact (not_lt_of_ge (largest v (mem_univ _))) (up (.inl v) x hx)
  · exact i.elim0

-- Keep the old prey sets and ranks, and give the new vertices empty prey sets.
/-- **Larger isolate budgets preserve realizability.** If a finite graph is realized with `k`
new isolated vertices and $k\le l$, it is realized with `l`.

Source: extension by isolated vertices in the definition of Kim, Lee, Park and Sano, [§1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1). -/
public theorem more [Finite V] {k l : ℕ} (h : Realizes G k) (le : k ≤ l) : Realizes G l := by
  classical
  obtain ⟨r, p, up, edges⟩ := realizes_iff_certificate.mp h
  let f : V ⊕ Fin k → V ⊕ Fin l := Sum.map id (Fin.castLE le)
  have inj : Function.Injective f := Sum.map_injective.mpr ⟨Function.injective_id,
    fun _ _ eq => Fin.ext (congrArg (fun t : Fin l => t.val) eq)⟩
  let P (z) : Finset V := if m : z ∈ Set.range f then p m.choose else ∅
  let R (z) : ℕ := if m : z ∈ Set.range f then r m.choose else 0
  have rp (z) : P (f z) = p z := by
    have m : f z ∈ Set.range f := ⟨z, rfl⟩; simp only [P, dite_eq_left m, inj m.choose_spec]
  have rr (z) : R (f z) = r z := by
    have m : f z ∈ Set.range f := ⟨z, rfl⟩; simp only [R, dite_eq_left m, inj m.choose_spec]
  have on {z x} (mem : x ∈ P z) : z ∈ Set.range f := by
    by_contra no; simp only [P, dite_eq_right no, notMem_empty] at mem
  apply realizes_iff_certificate.mpr; refine ⟨R, P, ?_, ?_⟩
  · intro z x mem
    obtain ⟨w, rfl⟩ := on mem
    change R (f (.inl x)) < R (f w); rw [rr, rr]; exact up w x (rp w ▸ mem)
  · intro x y; rw [edges]; refine and_congr_right (fun _ => ⟨?_, ?_⟩)
    · rintro ⟨z, hx, hy⟩; exact ⟨f z, rp z ▸ hx, rp z ▸ hy⟩
    · rintro ⟨z, hx, hy⟩; obtain ⟨w, rfl⟩ := on hx; exact ⟨w, rp w ▸ hx, rp w ▸ hy⟩

/-- **Exact feasible budgets for triangle-free connected graphs.** For a finite connected
triangle-free graph with $n\ge2$ vertices and $m$ edges, there is an acyclic realization with
$k$ new isolated vertices if and only if $m+2\le n+k$.

Source: Kim, Lee, Park and Sano, [proof of Proposition 1, p. 3](https://arxiv.org/pdf/1103.1028v2#page=3), plus extension by isolated vertices. -/
public theorem realizes_iff_count [Finite V] [Nontrivial V] (c : G.Connected) (h :
    G.CliqueFree 3) (k : ℕ) : Realizes G k ↔ G.edgeSet.ncard + 2 ≤ Nat.card V + k := by
  constructor
  · intro ok; obtain ⟨C, hC, le⟩ := cover_of_realizes ok; have := edges_le_cover h hC; omega
  · intro le; exact more (connected_realizes c) (by omega)

/-- **Nontrivial finite trees need exactly one isolate.** Every finite tree with at least two
vertices has competition number $1$.

Source: tree specialization of Kim, Lee, Park and Sano, [Proposition 1, p. 3](https://arxiv.org/pdf/1103.1028v2#page=3). -/
public theorem tree_number [Finite V] [Nontrivial V] (tree : G.IsTree) : number G = 1 := by
  rw [roberts tree.connected tree.isAcyclic.cliqueFree_three]
  have := tree.ncard_edgeSet_add_one; omega

-- All original vertices can point to the same new target.
/-- **Nontrivial finite complete graphs also need just one isolate.** For a finite type $V$
with at least two elements, the complete graph on $V$ has competition number $1$.

Source: direct common-prey example for Kim, Lee, Park and Sano, [§1, p. 1](https://arxiv.org/pdf/1103.1028v2#page=1). -/
public theorem complete_number (V : Type*) [Finite V] [Nontrivial V] : number (⊤ :
    SimpleGraph V) = 1 := by
  classical
  let _ := Fintype.ofFinite V; let G : SimpleGraph V := ⊤
  apply le_antisymm; swap
  · apply positive (G := G); intro x; obtain ⟨y, ne⟩ := exists_ne x; exact ⟨y, ne.symm⟩
  apply number_le
  apply realizes_iff_certificate.mpr
  refine ⟨Sum.elim (fun _ => 0) (fun _ => 1), Sum.elim (fun _ => ∅) (fun _ => univ), ?_, ?_⟩
  · rintro (x | i) a m
    · exact (notMem_empty a m).elim
    · exact Nat.zero_lt_one
  · intro x y; exact ⟨fun xy => ⟨xy.ne, .inr 0, mem_univ _, mem_univ _⟩, fun h => h.1⟩

/-- **Competition number of complete bipartite graphs.** With finite nonempty parts of sizes
`a,b`, the graph has `ab` edges and `a+b` vertices; the exact number of required extra
isolates is `ab+2−(a+b)`.

Source: complete bipartite specialization of Kim, Lee, Park and Sano, [Proposition 1, p. 3](https://arxiv.org/pdf/1103.1028v2#page=3). -/
public theorem complete_bipartite_number (A B :
    Type*) [Finite A] [Finite B] [Nonempty A] [Nonempty B] : number (completeBipartiteGraph A B) =
      Nat.card A * Nat.card B + 2 - (Nat.card A + Nat.card B) := by
  classical
  let G := completeBipartiteGraph A B
  have path (a : A) (b : B) : G.Reachable (.inl a) (.inr b) := (show G.Adj (.inl a) (.inr b) from
    Or.inl ⟨rfl, rfl⟩).reachable
  have c : G.Connected := ⟨by
    rintro (a | b) (d | f)
    · exact (path a (Classical.arbitrary B)).trans (path d _).symm
    · exact path a f
    · exact (path d b).symm
    · exact (path (Classical.arbitrary A) b).symm.trans (path _ f)⟩
  have ed : G.edgeSet.ncard = Nat.card A * Nat.card B := by
    have h := congrArg ENat.toNat (encard_edgeSet_completeBipartiteGraph (W₁ := A) (W₂ := B))
    simpa only [Set.ncard_def, G, ENat.toNat_mul, ENat.toNat_card] using h
  change number G = _
  rw [roberts c ((IsBipartite.completeBipartiteGraph A B).cliqueFree (by decide)), ed, Nat.card_sum]

end SimpleGraph.Competition
