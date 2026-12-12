/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Fintype.Perm
public import MathlibExt.Combinatorics.SimpleGraph.InducedDensity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Kelly counting and reconstruction from the unlabeled vertex deck

A card retains all edges between its surviving vertices. Multiplicities of isomorphic
cards matter; neither the deleted labels nor a common labeling of different cards is given.
-/
namespace SimpleGraph.VertexDeck
open Finset Function
variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype X] [DecidableEq X]

/-- **Finite graph isomorphism signature.** Record the order and the set of all adjacency
tables under numberings by the initial segment of that order. In a table, a pair of numbers
is present precisely when its vertices are adjacent. The order also records isolated vertices.

Source: Kelly, [*A congruence theorem for trees*, p. 961](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=2), for graph types; the finite orbit is an encoding of those types. -/
public abbrev Shape := ℕ × Finset (Finset (ℕ × ℕ))

private def picture (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (f : Fin k ≃ V) :=
  (univ.filter fun p : Fin k × Fin k => G.Adj (f p.1) (f p.2)).image fun p => (p.1.val, p.2.val)

private def orbit (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :=
  univ.image (picture G (k := k))

/-- **Unlabeled type of a finite graph.** The finite orbit of its adjacency table is
independent of vertex names, and equality of these types detects graph isomorphism exactly.
This exhaustive encoding is intended for small finite examples, not as a fast isomorphism test.

Source: Kelly, [p. 961, opening paragraph](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=2), for equality of type by adjacency-preserving vertex correspondence. -/
@[expose] public def shape (G : SimpleGraph V) [DecidableRel G.Adj] : Shape :=
  (Fintype.card V, univ.image fun f : Fin (Fintype.card V) ≃ V =>
    (univ.filter fun p : Fin (Fintype.card V) × Fin (Fintype.card V) => G.Adj (f p.1) (f p.2)).image
      fun p => (p.1.val, p.2.val))

private lemma picture_mem {k : ℕ} {Y : Type*} (K : SimpleGraph Y) [DecidableRel K.Adj]
    (h : Fin k ≃ Y) (i j : Fin k) :
      (i.val, j.val) ∈ picture K h ↔ K.Adj (h i) (h j) := by
    constructor
    · intro hp; obtain ⟨⟨a, b⟩, hab, eq⟩ := mem_image.mp hp
      obtain ⟨rfl, rfl⟩ : a = i ∧ b = j :=
        ⟨Fin.ext (congrArg Prod.fst eq), Fin.ext (congrArg Prod.snd eq)⟩
      exact (mem_filter.mp hab).2
    · intro adj; exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, adj⟩, rfl⟩
omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
private lemma table {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] {k : ℕ}
    (f : Fin k ≃ V) (g : Fin k ≃ W) : picture G f = picture H g ↔
      ∀ i j, G.Adj (f i) (f j) ↔ H.Adj (g i) (g j) := by
  constructor
  · intro eq i j; rw [← picture_mem G f, eq, picture_mem H g]
  · intro edges; unfold picture; congr 1; ext; simp [edges]

private lemma orbit_congr {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) (k : ℕ) :
    orbit G k = orbit H k := by
  ext b; constructor
  · intro m; obtain ⟨f, _, rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨f.trans e.toEquiv, mem_univ _, (table ..).mpr fun _ _ => e.map_rel_iff⟩
  · intro m; obtain ⟨f, _, rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨f.trans e.symm.toEquiv, mem_univ _,
      (table ..).mpr fun _ _ => e.symm.map_rel_iff⟩

/-- **Faithfulness of the unlabeled graph type.** Equality of the finite signatures is
equivalent to existence of an actual graph isomorphism; no ordering of the vertices is fixed.

Source: Kelly, [p. 961](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=2), for isomorphism types. -/
public theorem shape_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    shape G = shape H ↔ Nonempty (G ≃g H) := by
  constructor
  · intro eq; have n := congrArg Prod.fst eq; have o := congrArg Prod.snd eq
    change Fintype.card V = Fintype.card W at n
    change orbit G (Fintype.card V) = orbit H (Fintype.card W) at o; rw [← n] at o
    let f := (Fintype.equivFin V).symm
    have m : picture G f ∈ orbit G _ := mem_image_of_mem _ (mem_univ _)
    rw [o] at m; obtain ⟨g, _, k⟩ := mem_image.mp m; refine ⟨⟨f.symm.trans g, ?_⟩⟩
    intro x y; simpa [f] using (table ..).mp k (f.symm x) (f.symm y)
  · rintro ⟨e⟩
    change (Fintype.card V, orbit G (Fintype.card V)) = (Fintype.card W, orbit H (Fintype.card W))
    rw [Fintype.card_congr e.toEquiv, orbit_congr e]

private abbrev subgraph (G : SimpleGraph V) (U : Finset V) := G.induce (U : Set V)

private abbrev deleted (G : SimpleGraph V) (x : V) := subgraph G (univ.erase x)

/-- **Unlabeled vertex deck, with multiplicities.** Delete one vertex at a time, take the
type of each remaining induced graph, and forget the order of the cards. Two vertices with
isomorphic deletions still contribute two cards.

Source: Kelly, [p. 961, definition of the cards](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=2). -/
@[expose] public def deck (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset Shape :=
  (univ : Finset V).val.map fun x => shape (G.induce ((univ.erase x : Finset V) : Set V))
omit [DecidableEq V] [DecidableEq W] in
private lemma match_labels {K : Type*} (f : V → K) (g : W → K) :
    univ.val.map f = univ.val.map g ↔ ∃ e : V ≃ W, ∀ x, g (e x) = f x := by
  classical
  constructor
  · intro eq; have size (k : K) : Fintype.card {x // f x = k}=Fintype.card {y // g y = k} := by
      have h := congrArg (Multiset.count k) eq; rw [Multiset.count_map, Multiset.count_map] at h
      simpa [Fintype.card_subtype, Finset.card, Finset.filter_val, eq_comm (a := k)] using h
    let e := (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight fun k => Fintype.equivOfCardEq (size k)).trans
        (Equiv.sigmaFiberEquiv g))
    exact ⟨e, fun x => ((Fintype.equivOfCardEq (size (f x))) ⟨x, rfl⟩).prop⟩
  · rintro ⟨e, he⟩; have mem : (univ : Finset W) = univ.map e.toEmbedding := by ext; simp
    rw [mem]; change _ = (univ.val.map e).map g; rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => (he x).symm

/-- **What equality of decks supplies.** The missing vertices can be paired bijectively
so that their remaining graphs are isomorphic. Each card gets its own isomorphism; these
are not assumed to agree on overlaps or to be restrictions of the vertex pairing.

Source: Kelly, [p. 961, opening paragraph](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=2), for the correspondence by type and frequency. -/
public theorem deck_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] : deck G = deck H ↔
    ∃ e : V ≃ W, ∀ x, Nonempty (G.induce ((univ.erase x : Finset V) : Set V) ≃g
      H.induce ((univ.erase (e x) : Finset W) : Set W)) := by
  unfold deck; rw [match_labels]; apply exists_congr; intro e
  apply forall_congr'; intro x; rw [eq_comm, shape_eq_iff]

/-- **Occurrences of an induced type inside a vertex set.** Count subsets, not embeddings.
In particular a highly symmetric induced graph is counted once on its vertex set, not once
for each of its automorphisms.

Source: Kelly, [Lemma 1, pp. 961–962](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=2), double-counting occurrences; here each occurrence is induced. -/
@[expose] public def occurrences (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (k : Shape) : ℕ :=
  (U.powerset.filter fun S : Finset V => shape (G.induce (S : Set V)) = k).card
omit [Fintype V] in
private lemma order_of {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {k}
    (h : shape (subgraph G S) = k) : S.card = k.1 := by
  simpa [shape] using congrArg Prod.fst h

omit [Fintype V] in
/-- **Counts of a represented induced pattern.** When the query type comes from a graph
on $r$ vertices, counting matching signatures gives the usual induced-copy count on the
specified host vertices. Neither count labels the copies or divides by automorphisms.

Source: Kelly, [Lemma 1, pp. 961–962](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=2),
for the double count on paired trees. Its specialization to induced vertex sets here
identifies the finite signature count with the existing induced-copy count. -/
public theorem occurrences_eq_inducedCountIn {r : ℕ} (H : SimpleGraph (Fin r)) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    occurrences G U (shape H) =
      MathlibExt.Combinatorics.SimpleGraph.InducedDensity.inducedCountIn H G U := by
  classical
  unfold occurrences MathlibExt.Combinatorics.SimpleGraph.InducedDensity.inducedCountIn
  apply congrArg Finset.card; ext S
  simp only [mem_filter, mem_powerset, mem_powersetCard]
  constructor
  · rintro ⟨sub, eq⟩; obtain ⟨i⟩ := (shape_eq_iff ..).mp eq
    exact ⟨⟨sub, by simpa using Fintype.card_congr i.toEquiv⟩, ⟨i.symm⟩⟩
  · rintro ⟨⟨sub, _⟩, ⟨i⟩⟩; exact ⟨sub, (shape_eq_iff ..).mpr ⟨i.symm⟩⟩

/-- **Kelly's counting identity for induced subgraphs.** Summing the number of occurrences
of a type of order $r$ across all vertex-deleted cards gives $n-r$ times its number of
occurrences in the graph. Each occurrence is on precisely the cards deleting a vertex
outside its own vertex set. This includes the empty induced graph.

Source: Paul J. Kelly, [*A congruence theorem for trees*, Lemma 1, pp. 961–962](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=2), for the vertex-incidence double count on paired trees. Here it is applied to induced
vertex sets in any finite simple graph, including the empty pattern. -/
public theorem counting (G : SimpleGraph V) [DecidableRel G.Adj] (k : Shape) :
    (∑ x : V, occurrences G (univ.erase x) k) = (Fintype.card V - k.1) * occurrences G univ k := by
  classical
  let P := univ.powerset.filter fun S => shape (subgraph G S) = k
  have slice (x : V) : (univ.erase x).powerset.filter (fun S => shape (subgraph G S) = k) =
      P.filter fun S => x ∉ S := by
    ext S; simp only [P, mem_filter, mem_powerset, subset_univ, true_and]
    rw [subset_erase]; simp [and_comm]
  unfold occurrences; conv_lhs => simp only [slice, card_filter]
  rw [sum_comm]
  change _ = _ * P.card; rw [Nat.mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl; intro S hS
  rw [← card_filter, filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ S), card_univ,
     order_of (mem_filter.mp hS).2]

omit [Fintype V] [Fintype W] in
private lemma push_shape {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (f : G ↪g H) (S : Finset V) : shape (subgraph G S) = shape (subgraph H (S.image f)) := by
  apply (shape_eq_iff ..).mpr; let g (x : S) : ↥(S.image f) := ⟨f x.val, mem_image_of_mem _ x.prop⟩
  have bij : Bijective g := ⟨fun x y h => Subtype.ext (f.injective (congrArg Subtype.val h)), by
    rintro ⟨z, hz⟩; obtain ⟨x, hx, rfl⟩ := mem_image.mp hz; exact ⟨⟨x, hx⟩, rfl⟩⟩
  exact ⟨⟨Equiv.ofBijective g bij, fun {_ _} => f.map_rel_iff⟩⟩
omit [Fintype V] [Fintype W] in
private lemma push_count {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (f : G ↪g H) (U : Finset V) (k : Shape) : occurrences H (U.image f) k = occurrences G U k := by
  let D := U.powerset.filter fun S => shape (subgraph G S) = k
  have eq : (U.image f).powerset.filter (fun S => shape (subgraph H S) = k) =
      D.image (fun S => S.image f) := by
    rw [powerset_image]; ext S; constructor
    · intro h; obtain ⟨hi, sh⟩ := mem_filter.mp h; obtain ⟨A, hA, rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨A, mem_filter.mpr ⟨hA, (push_shape f A).trans sh⟩, rfl⟩
    · intro h; obtain ⟨A, hA, rfl⟩ := mem_image.mp h; obtain ⟨hi, sh⟩ := mem_filter.mp hA
      exact mem_filter.mpr ⟨mem_image_of_mem _ hi, (push_shape f A).symm.trans sh⟩
  unfold occurrences
  rw [eq, card_image_of_injOn
    ((image_injOn_powerset_of_injOn f.injective.injOn).mono (filter_subset ..))]
omit [Fintype V] in
private lemma inside (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : Shape) :
    occurrences (subgraph G U) univ k = occurrences G U k := by
  let f := Embedding.induce (G := G) (U : Set V)
  have eq : univ.image f = U := by ext x; simp [f]
  exact (show occurrences G (univ.image f) k = _ from push_count f univ k).symm.trans
    (congrArg (fun S => occurrences G S k) eq)

private lemma transport {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) (k) :
    occurrences G univ k = occurrences H univ k := by
  have all : univ.image e.toEmbedding = univ := by ext y; simp [e.surjective y]
  have h := push_count e.toEmbedding univ k; rw [all] at h; exact h.symm
omit [Fintype V] [Fintype W] in
private lemma local_count {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] {S : Finset V} {T : Finset W} (k)
    (eq : shape (subgraph G S) = shape (subgraph H T)) :
    occurrences G S k = occurrences H T k := by
  obtain ⟨e⟩ := (shape_eq_iff ..).mp eq; rw [← inside G, ← inside H]; exact transport e k

/-- **Proper induced counts are determined by the deck.** Equal unlabeled decks give the
same number of induced copies of every smaller type. The strict order inequality permits
cancellation of the positive number of cards on which each copy survives.

Source: Kelly, [Lemma 1, pp. 961–962](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=2), with induced copies counted by vertex set. -/
public theorem proper_counts {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (eq : deck G = deck H) (k : Shape)
    (lt : k.1 < Fintype.card V) : occurrences G univ k = occurrences H univ k := by
  obtain ⟨e, matchCard⟩ := (deck_eq_iff ..).mp eq; have n := Fintype.card_congr e
  have sums := Fintype.sum_equiv e (fun x => occurrences G (univ.erase x) k)
    (fun y => occurrences H (univ.erase y) k)
    (fun x => local_count k ((shape_eq_iff ..).mpr (matchCard x)))
  rw [counting, counting, ← n] at sums; exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt lt) sums

private lemma off (v : V) : ((univ.erase v : Finset V) : Set V) = {v}ᶜ := by ext; simp

private lemma reachable_off (G : SimpleGraph V) (x : V) (c : (deleted G x).Connected)
    {v z : V} (vx : v ≠ x) (zx : z ≠ x) : G.Reachable v z := by
  exact (c.preconnected ⟨v, mem_erase.mpr ⟨vx, mem_univ _⟩⟩
    ⟨z, mem_erase.mpr ⟨zx, mem_univ _⟩⟩).map (Embedding.induce _).toHom

/-- **Connectivity is recognizable from the vertex deck.** A graph of order at least three
is connected exactly when at least two distinct cards are connected. A spanning tree has two
leaves, either of which can be deleted; conversely the two connected cards overlap and cover
all vertices, giving paths in the original graph.

Source: Kelly, [p. 968, final paragraph](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=9), for the disconnected reconstruction result; the two-card test is derived here. -/
public theorem connected_iff_two (G : SimpleGraph V) (three : 3 ≤ Fintype.card V) : G.Connected ↔
    ∃ x y : V, x ≠ y ∧ (G.induce ((univ.erase x : Finset V) : Set V)).Connected ∧
      (G.induce ((univ.erase y : Finset V) : Set V)).Connected := by
  classical
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro h; obtain ⟨T, le, tree⟩ := h.exists_isTree_le
    obtain ⟨x, y, ne, hx, hy⟩ := tree.exists_ne_and_degree_eq_one
    have keep {z : V} (hz : T.degree z = 1) : (deleted G z).Connected := by
      change (G.induce ((univ.erase z : Finset V) : Set V)).Connected; rw [off]
      exact (tree.connected.induce_compl_singleton_of_degree_eq_one hz).mono (fun _ _ a => le a)
    exact ⟨x, y, ne, keep hx, keep hy⟩
  · rintro ⟨x, y, ne, cx, cy⟩
    have outside : ∃ z : V, z ∉ ({x, y} : Finset V) := by
      by_contra! h; have le : (univ : Finset V) ⊆ {x, y} := fun z _ => h z
      have n := card_le_card le; rw [card_univ, card_pair ne] at n; omega
    obtain ⟨z, hz⟩ := outside; simp only [mem_insert, mem_singleton, not_or] at hz
    have reach (v : V) : G.Reachable v z := by
      by_cases vx : v = x
      · exact reachable_off G y cy (vx ▸ ne) hz.2
      · exact reachable_off G x cx vx hz.1
    exact ⟨fun u v => (reach u).trans (reach v).symm⟩

private lemma conn_transfer {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (eq : deck G = deck H)
    (three : 3 ≤ Fintype.card V) : G.Connected ↔ H.Connected := by
  obtain ⟨e, cardIso⟩ := (deck_eq_iff ..).mp eq
  rw [connected_iff_two G three, connected_iff_two H (Fintype.card_congr e ▸ three)]
  constructor
  · rintro ⟨u, v, ne, cu, cv⟩
    exact ⟨_, _, e.injective.ne ne, (cardIso u).some.connected_iff.mp cu,
       (cardIso v).some.connected_iff.mp cv⟩
  · rintro ⟨u, v, ne, cu, cv⟩; obtain ⟨u, rfl⟩ := e.surjective u; obtain ⟨v, rfl⟩ := e.surjective v
    exact ⟨_, _, fun eq => ne (congrArg e eq), (cardIso u).some.connected_iff.mpr cu,
      (cardIso v).some.connected_iff.mpr cv⟩

/-- **Reading an adjacency table.** On the first $n$ vertices use the off-diagonal pairs
of the table in either order. For a picture of an actual graph this recovers that graph up
to relabeling.

Source: the graph-type convention in Kelly, [p. 961](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=2);
reading a table is part of the finite representation here. -/
@[expose] public def graphOf (n : ℕ) (b : Finset (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  fromRel fun i j => (i.val, j.val) ∈ b

public instance graphOfDecidable (n : ℕ) (b : Finset (ℕ × ℕ)) : DecidableRel (graphOf n b).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ ((i.val, j.val) ∈ b ∨ (j.val, i.val) ∈ b)))

private def decodeIso (G : SimpleGraph V) [DecidableRel G.Adj] {n} (f : Fin n ≃ V) :
    graphOf n (picture G f) ≃g G where
  __ := f
  map_rel_iff' := by
    intro i j; change G.Adj (f i) (f j) ↔ i ≠ j ∧ (_ ∨ _); dsimp only; rw [picture_mem, picture_mem]
    exact ⟨fun a => ⟨f.injective.ne_iff.mp a.ne, Or.inl a⟩, fun a => a.2.elim id Adj.symm⟩

/-! ## Component counts by descending order -/

/-- **Induced-copy table between unlabeled types.** In a type of a host graph count
occurrences of a smaller type. The maximum over its numberings is independent of the
numbering for every actual host, and zero for an empty collection of tables.

Source: Kelly, [Lemma 1, pp. 961–962](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=2), for occurrence counts of graph types. -/
@[expose] public def incidence (host pattern : Shape) :=
  host.2.sup fun b => occurrences (graphOf host.1 b) univ pattern

private lemma incidence_eq (G : SimpleGraph V) [DecidableRel G.Adj] (k : Shape) :
    incidence (shape G) k = occurrences G univ k := by
  change (orbit G (Fintype.card V)).sup _ = _; apply le_antisymm
  · apply Finset.sup_le; intro b hb; obtain ⟨f, _, rfl⟩ := mem_image.mp hb
    exact (transport (decodeIso G f) k).le
  · let f := (Fintype.equivFin V).symm; apply le_trans (transport (decodeIso G f) k).symm.le
    apply Finset.le_sup (f := fun b => occurrences (graphOf (Fintype.card V) b) univ k)
    exact mem_image_of_mem _ (mem_univ _)

private def Live (k : Shape) := ∃ b ∈ k.2, (graphOf k.1 b).Connected

private lemma live_iff (G : SimpleGraph V) [DecidableRel G.Adj] : Live (shape G) ↔ G.Connected := by
  constructor
  · rintro ⟨b, hb, c⟩; obtain ⟨f, _, rfl⟩ := mem_image.mp hb
    exact (decodeIso G f).connected_iff.mp c
  · intro h; let f := (Fintype.equivFin V).symm
    exact ⟨_, mem_image_of_mem _ (mem_univ f), (decodeIso G f).connected_iff.mpr h⟩

private def compShape (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.ConnectedComponent) :=
  shape (subgraph G c.supp.toFinset)

private lemma block_conn (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.ConnectedComponent) :
    (subgraph G c.supp.toFinset).Connected := by
  change (G.induce (c.supp.toFinset : Set V)).Connected; rw [Set.coe_toFinset]
  exact c.connected_toSimpleGraph

private lemma single_block (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (c : (subgraph G S).Connected) :
    ∃! b : G.ConnectedComponent, S ⊆ b.supp.toFinset := by
  obtain ⟨⟨x, hx⟩⟩ := c.nonempty
  refine ⟨G.connectedComponentMk x, ?_, ?_⟩
  · intro y hy; apply Set.mem_toFinset.mpr; apply ConnectedComponent.sound
    exact (c.preconnected ⟨y, hy⟩ ⟨x, hx⟩).map (Embedding.induce _).toHom
  · intro d hd; exact (ConnectedComponent.mem_supp_iff ..).mp (Set.mem_toFinset.mp (hd hx)) |>.symm

private lemma block_sum (G : SimpleGraph V) [DecidableRel G.Adj] (k : Shape) (live : Live k) :
    occurrences G univ k = ∑ c : G.ConnectedComponent, incidence (compShape G c) k := by
  classical
  let P := (univ : Finset V).powerset.filter fun S => shape (subgraph G S) = k
  have localEq (c : G.ConnectedComponent) : incidence (compShape G c) k =
        ∑ S ∈ P, if S ⊆ c.supp.toFinset then 1 else 0 := by
    rw [compShape, incidence_eq, inside, ← card_filter]; unfold occurrences
    apply congrArg Finset.card; ext S
    simp [P, and_comm]
  simp_rw [localEq]; rw [sum_comm]; change P.card = _; calc
    P.card = ∑ _S ∈ P, 1 := by simp
    _ = _ := by
      apply sum_congr rfl; intro S hS; rw [← card_filter]; symm
      apply card_eq_one_iff_existsUnique.mpr
      have eq := (mem_filter.mp hS).2; have conn := (live_iff (subgraph G S)).mp (eq ▸ live)
      simpa using single_block G conn
omit [Fintype V] in
private lemma diagonal {G : SimpleGraph V} [DecidableRel G.Adj] (U : Finset V) (k : Shape)
    (le : U.card ≤ k.1) :
    occurrences G U k = if shape (subgraph G U) = k then 1 else 0 := by
  unfold occurrences; split_ifs with h
  · apply card_eq_one.mpr; refine ⟨U, ?_⟩
    ext S; simp only [mem_filter, mem_powerset, mem_singleton]; constructor
    · rintro ⟨sub, eq⟩; exact eq_of_subset_of_card_le sub (le.trans_eq (order_of eq).symm)
    · rintro rfl; exact ⟨Subset.rfl, h⟩
  · apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr; intro S hS eq
    exact h (eq_of_subset_of_card_le (mem_powerset.mp hS) (le.trans_eq (order_of eq).symm) ▸ eq)

/-- **Component inventory.** The multiset gives one unlabeled type per connected component;
isomorphic components are retained with their full multiplicity.

Source: Kelly, [p. 968, final paragraph](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=9), for reconstruction in the disconnected case; the inventory here groups components by type. -/
@[expose] public def inventory (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset Shape :=
  univ.val.map fun c : G.ConnectedComponent => shape (G.induce (c.supp.toFinset : Set V))

private lemma number (G : SimpleGraph V) [DecidableRel G.Adj] (k : Shape) :
    (inventory G).count k = (univ.filter (fun c => compShape G c = k)).card := by
  change ((univ : Finset G.ConnectedComponent).val.map (compShape G)).count k = _
  simp [Multiset.count_map, Finset.card, Finset.filter_val, eq_comm (a := k)]

private lemma tally (G : SimpleGraph V) [DecidableRel G.Adj] (k : Shape) (live : Live k)
    (U : Finset Shape) (sub : (inventory G).toFinset ⊆ U) :
    occurrences G univ k = ∑ t ∈ U, (inventory G).count t * incidence t k := by
  rw [block_sum G k live]
  have cover (c : G.ConnectedComponent) (_ : c ∈ univ) : compShape G c ∈ U :=
    sub (by simp [inventory, compShape])
  rw [← sum_fiberwise_of_maps_to' cover (fun t => incidence t k)]
  apply sum_congr rfl; intro t _; simp [number]

private lemma type_prop (G : SimpleGraph V) [DecidableRel G.Adj] {c : G.ConnectedComponent}
    (nc : ¬G.Connected) :
    (compShape G c).1 < Fintype.card V := by
  change Fintype.card c.supp.toFinset < _; rw [Fintype.card_coe, ← card_univ]
  apply card_lt_card; apply ssubset_univ_iff.mpr; intro eq
  have cc := block_conn G c; rw [eq] at cc; apply nc; apply (induceUnivIso G).connected_iff.mp
  change (G.induce ((univ : Finset V) : Set V)).Connected at cc; rw [coe_univ] at cc; exact cc

private lemma known (G : SimpleGraph V) [DecidableRel G.Adj] {t} (m : t ∈ (inventory G).toFinset) :
    Live t ∧ (∀ k : Shape, t.1 ≤ k.1 → incidence t k = if t = k then 1 else 0) ∧
    (¬G.Connected → t.1 < Fintype.card V) := by
  obtain ⟨c, _, rfl⟩ : ∃ c ∈ (univ : Finset G.ConnectedComponent), compShape G c = t := by
    simpa [inventory, compShape] using m
  refine ⟨(live_iff _).mpr (block_conn G c), ?_, fun h => type_prop G h⟩
  intro k le; rw [compShape, incidence_eq, inside]
  exact diagonal _ k (by simpa [compShape, shape] using le)

private lemma broader (G : SimpleGraph V) [DecidableRel G.Adj] (k : Shape) (live : Live k)
    (U : Finset Shape)
    (mem : k ∈ U) (covers : (inventory G).toFinset ⊆ U) :
    occurrences G univ k = (inventory G).count k +
      ∑ t ∈ U.filter (fun t => k.1 < t.1), (inventory G).count t * incidence t k := by
  classical
  rw [tally G k live U covers, sum_filter]
  have ident (t) (_ : t ∈ U) : (inventory G).count t * incidence t k =
      (if t = k then (inventory G).count k else 0) +
      if k.1 < t.1 then (inventory G).count t * incidence t k else 0 := by
    by_cases h : t ∈ (inventory G).toFinset
    · by_cases le : k.1 < t.1
      · have ne : t ≠ k := fun eq => (Nat.lt_irrefl _) (eq ▸ le); simp [le, ne]
      · rw [(known G h).2.1 k (Nat.le_of_not_gt le)]; split_ifs <;> simp_all
    · have zero : (inventory G).count t = 0 := Multiset.count_eq_zero.mpr (by simpa using h)
      by_cases eq : t = k <;> simp_all
  rw [sum_congr rfl ident, sum_add_distrib]; simp [mem]

/-- **Descending component-count recurrence.** For a type present among the components,
its total number of induced copies equals its component multiplicity plus the copies inside
strictly larger components. The latter contribution is counted with multiplicity using only
the induced-copy table between types. This is the triangular system used in reconstruction.

Source: Kelly, [Lemma 1, pp. 961–962 and the disconnected case on p. 968](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=9); the explicit recurrence is derived here. -/
public theorem component_recurrence (G : SimpleGraph V) [DecidableRel G.Adj] (k : Shape)
    (b : k ∈ (inventory G).toFinset) :
    occurrences G univ k = (inventory G).count k +
      ∑ t ∈ (inventory G).toFinset.filter (fun t => k.1 < t.1),
        (inventory G).count t * incidence t k :=
  broader G k (known G b).1 _ b Subset.rfl

/-- **Reading a proper induced count directly from the deck.** Sum the occurrence counts
inside the cards and divide by the number of deleted vertices that can miss a given copy.
For an actual deck and a smaller pattern this division is exact. It does not require knowing
a vertex labeling of the original graph or reconstructing the graph first.

Source: Kelly, [Lemma 1, pp. 961–962](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=2). -/
@[expose] public def fromCards (D : Multiset Shape) (k : Shape) :=
  (D.map fun t => incidence t k).sum / (D.card - k.1)

private lemma card_total (G : SimpleGraph V) [DecidableRel G.Adj] (k : Shape) :
    ((deck G).map fun t => incidence t k).sum = (Fintype.card V - k.1) * occurrences G univ k := by
  rw [← counting]; unfold deck; rw [Multiset.map_map]
  change (∑ x : V, incidence (shape (deleted G x)) k) = _
  exact sum_congr rfl fun x _ => (incidence_eq _ k).trans (inside ..)

/-- **Correctness of the deck count.** For every smaller pattern the quotient computed
from the unlabeled cards is its actual number of induced vertex-set copies in the host.

Source: Kelly, [Lemma 1, pp. 961–962](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=2). -/
public theorem fromCards_eq (G : SimpleGraph V) [DecidableRel G.Adj] (k : Shape)
    (lt : k.1 < Fintype.card V) : fromCards (deck G) k = occurrences G univ k := by
  rw [fromCards, card_total]; simp [deck, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt lt)]

/-- **Candidate component types on the cards.** Take the connected induced types occurring
on at least one card. This finite candidate set can include a type that is not a component
of the unknown host.

Source: Kelly, [p. 968](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=9),
for disconnected reconstruction. The explicit candidate enumeration is derived here. -/
@[expose] public def candidates (D : Multiset Shape) : Finset Shape :=
  D.toFinset.biUnion fun t => t.2.biUnion fun b =>
    let G := graphOf t.1 b
    ((univ : Finset (Fin t.1)).powerset.filter fun S : Finset (Fin t.1) =>
      (G.induce (S : Set (Fin t.1))).Connected).image
      fun S : Finset (Fin t.1) => shape ((graphOf t.1 b).induce (S : Set (Fin t.1)))

private lemma candidate_mem (D : Multiset Shape) (k : Shape) :
    k ∈ candidates D ↔ Live k ∧ ∃ t ∈ D, 0 < incidence t k := by
  classical
  simp only [candidates, mem_biUnion, Multiset.mem_toFinset, mem_image, mem_filter,
    mem_powerset, subset_univ, true_and]
  constructor
  · rintro ⟨t, ht, b, hb, S, cc, rfl⟩
    refine ⟨(live_iff _).mpr cc, t, ht,
      lt_of_lt_of_le ?_ (Finset.le_sup (f := fun b => occurrences (graphOf t.1 b) univ _) hb)⟩
    exact card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), rfl⟩⟩
  · rintro ⟨live, t, ht, gt⟩; have ex : ∃ b ∈ t.2, 0 < occurrences (graphOf t.1 b) univ k := by
      by_contra! h; exact (Nat.not_le_of_gt gt) (Finset.sup_le h)
    obtain ⟨b, hb, h⟩ := ex; obtain ⟨S, hS⟩ := card_pos.mp h; have sh := (mem_filter.mp hS).2
    exact ⟨t, ht, b, hb, S, (live_iff _).mp (sh ▸ live), sh⟩

private lemma candidates_cover (G : SimpleGraph V) [DecidableRel G.Adj] (nc : ¬G.Connected) :
    (inventory G).toFinset ⊆ candidates (deck G) := by
  intro k hk; obtain ⟨live, _, small⟩ := known G hk; refine (candidate_mem ..).mpr ⟨live, ?_⟩
  have occ : 0 < occurrences G univ k := by
    obtain ⟨c, _, sh⟩ : ∃ c ∈ (univ : Finset G.ConnectedComponent), compShape G c = k := by
      simpa [inventory, compShape] using hk
    exact card_pos.mpr ⟨c.supp.toFinset, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), sh⟩⟩
  by_contra! h
  have zero : ((deck G).map fun t => incidence t k).sum = 0 := Multiset.sum_eq_zero_iff.mpr (by
    intro j hj; obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hj
    exact Nat.eq_zero_of_le_zero (h t ht))
  rw [card_total] at zero
  exact (Nat.ne_of_gt (Nat.mul_pos (Nat.sub_pos_of_lt (small nc)) occ)) zero

private lemma candidates_smaller (G : SimpleGraph V) [DecidableRel G.Adj] {k}
    (h : k ∈ candidates (deck G)) : k.1 < Fintype.card V := by
  obtain ⟨_, t, ht, pos⟩ := (candidate_mem ..).mp h
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp ht; rw [incidence_eq, inside] at pos
  obtain ⟨S, hS⟩ := card_pos.mp pos; obtain ⟨sub, sh⟩ := mem_filter.mp hS
  have card := card_le_card (mem_powerset.mp sub)
  rw [order_of sh, card_erase_of_mem (mem_univ _), card_univ] at card
  have posV := Fintype.card_pos_iff.mpr ⟨x⟩; omega

private def descend (D : Multiset Shape) (U : Finset Shape) : ℕ → Shape → ℕ
  | 0, _ => 0
  | d + 1, k => if k ∈ U then
      fromCards D k - ∑ t ∈ U.filter (fun t => k.1 < t.1), descend D U d t * incidence t k
    else 0

/-- **Reconstruction of a component multiplicity from unlabeled cards.** Enumerate the
connected induced types present on the cards, then subtract larger components' contributions
to the induced-copy counts. The deck size bounds the number of strictly increasing orders.
This exhaustive procedure takes a deck and query type only, not the original graph.

Source: Kelly, [Lemma 1, pp. 961–962 and the disconnected case on p. 968](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=9); the finite algorithm implements the descending argument. -/
@[expose] public def multiplicity (D : Multiset Shape) (k : Shape) : ℕ :=
  let U := candidates D
  Nat.rec (motive := fun _ => Shape → ℕ) (fun _ => 0) (fun _ prev t =>
    if t ∈ U then fromCards D t - ∑ q ∈ U.filter (fun q => t.1 < q.1), prev q * incidence q t
    else 0) D.card k

/-- **Correctness of the component decoder.** For a disconnected graph, querying its deck
for an isomorphism type returns the exact number of connected components of that type.
The procedure also returns zero for types that are not components.

Source: Kelly, [p. 968, final paragraph](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=9), with an explicit descent and multiplicity calculation here. -/
public theorem multiplicity_eq (G : SimpleGraph V) [DecidableRel G.Adj] (nc : ¬G.Connected)
    (k : Shape) : multiplicity (deck G) k = (inventory G).count k := by
  let U := candidates (deck G); have covers := candidates_cover G nc
  have ok (d : ℕ) (t : Shape) (le : Fintype.card V - t.1 ≤ d) :
      descend (deck G) U d t = (inventory G).count t := by
    induction d generalizing t with
    | zero =>
      have no : t ∉ inventory G := fun m => by
        have := candidates_smaller G (covers (Multiset.mem_toFinset.mpr m)); omega
      simp [descend, no]
    | succ d ih =>
      by_cases yes : t ∈ U
      · rw [descend, ite_eq_left yes, fromCards_eq G t (candidates_smaller G yes),
          broader G t ((candidate_mem ..).mp yes).1 U yes covers]
        have corr : (∑ q ∈ U.filter (fun q => t.1 < q.1), descend (deck G) U d q * incidence q t) =
            ∑ q ∈ U.filter (fun q => t.1 < q.1), (inventory G).count q * incidence q t := by
          apply sum_congr rfl; intro q hq; obtain ⟨mem, lt⟩ := mem_filter.mp hq
          have sm := candidates_smaller G mem
          rw [ih q (by omega)]
        rw [corr, Nat.add_sub_cancel]
      · have no : t ∉ inventory G := fun m => yes (covers (Multiset.mem_toFinset.mpr m))
        simp [descend, yes, no]
  have calc_eq (d : ℕ) (t : Shape) : Nat.rec (motive := fun _ => Shape → ℕ) (fun _ => 0)
      (fun _ prev k => if k ∈ U then fromCards (deck G) k -
        ∑ q ∈ U.filter (fun q => k.1 < q.1), prev q * incidence q k else 0) d t =
      descend (deck G) U d t := by
    induction d generalizing t with
    | zero => rfl
    | succ d ih => simp only [descend, ih]
  rw [multiplicity, calc_eq]; apply ok; simp [deck]

/-- **The deck determines every component multiplicity in the disconnected case.** In
descending order of component size, subtract the contributions of larger types. All types
of components in either graph have order strictly below the deck's vertex count, so each
required total is supplied by Kelly's counting lemma.

Source: Kelly, [Lemma 1, pp. 961–962 and p. 968, final paragraph](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=9); the descending comparison is derived here. -/
public theorem recover_inventory {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (three : 3 ≤ Fintype.card V) (nc : ¬G.Connected) (eq : deck G = deck H) :
    inventory G = inventory H := by
  have nh := (conn_transfer eq three).not.mp nc
  apply Multiset.ext.mpr; intro k; rw [← multiplicity_eq G nc, eq, multiplicity_eq H nh]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
private lemma assemble {G : SimpleGraph V} {H : SimpleGraph W}
    (p : G.ConnectedComponent ≃ H.ConnectedComponent)
    (g : ∀ c : G.ConnectedComponent, c.toSimpleGraph ≃g (p c).toSimpleGraph) :
    Nonempty (G ≃g H) := by
  let f : V ≃ W := G.verticesEquivSigmaConnectedComponent.trans
    ((Equiv.sigmaCongr p (fun c => (g c).toEquiv)).trans
      H.verticesEquivSigmaConnectedComponent.symm)
  have value (c : G.ConnectedComponent) (x : c) : f x.val = (g c x).val := by
    rcases x with ⟨x, mem⟩; change G.connectedComponentMk x = c at mem; subst c; rfl
  have comp (x : V) : H.connectedComponentMk (f x) = p (G.connectedComponentMk x) := by
    rw [show f x = _ from value (G.connectedComponentMk x) ⟨x, rfl⟩]; exact (g _ ⟨_, rfl⟩).prop
  refine ⟨⟨f, ?_⟩⟩; intro x y
  by_cases same : G.connectedComponentMk y = G.connectedComponentMk x
  · let a : G.connectedComponentMk x := ⟨x, rfl⟩; let b : G.connectedComponentMk x := ⟨y, same⟩
    rw [show f x = _ from value _ a, show f y = _ from value _ b]; exact (g _).map_rel_iff
  · have no : ¬G.Adj x y :=
      fun adj => same (ConnectedComponent.connectedComponentMk_eq_of_adj adj.symm)
    have no' : ¬H.Adj (f x) (f y) := by
      intro adj; have h := ConnectedComponent.connectedComponentMk_eq_of_adj adj.symm
      rw [comp, comp] at h; exact same (p.injective h)
    simp [no, no']

/-- **Assembling isomorphisms of connected components.** Equal component inventories suffice
for graph isomorphism. Match equal-type components with multiplicity, and combine their
vertex isomorphisms. No edge can join two different components.

Source: Kelly, [p. 968, final paragraph](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=9), for disconnected reconstruction; the explicit component assembly is derived here. -/
public theorem of_inventory {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (eq : inventory G = inventory H) :
    Nonempty (G ≃g H) := by
  classical
  obtain ⟨p, h⟩ := (match_labels (compShape G) (compShape H)).mp eq
  apply assemble p; intro c; have i := (shape_eq_iff ..).mp (h c).symm
  change Nonempty (G.induce (c.supp.toFinset : Set V) ≃g
    H.induce ((p c).supp.toFinset : Set W)) at i
  rw [Set.coe_toFinset, Set.coe_toFinset] at i; exact i.some

/-- **Reconstruction of disconnected finite simple graphs.** A disconnected graph with at
least three vertices is determined up to isomorphism by its full multiset of unlabeled
vertex-deleted induced subgraphs. The competitor is *not* assumed disconnected. The card
isomorphisms need not be compatible with any preassigned correspondence of vertices.

Source: Paul J. Kelly, [*A congruence theorem for trees*, Pacific J. Math. 7 (1957), p. 968, final paragraph](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=9). The component recurrence and assembly give the proof here. -/
public theorem disconnected {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (three : 3 ≤ Fintype.card V) (nc : ¬G.Connected) (eq : deck G = deck H) : Nonempty (G ≃g H) :=
  of_inventory (recover_inventory three nc eq)

/-! ## Ordinary copies and complement reconstruction -/

/-- **Occurrences of an ordinary subgraph.** Choose its vertex set, then an edge subgraph
on exactly those vertices, isomorphic to the pattern. Edges of the host need not be retained:
a triangle therefore contains three ordinary spanning paths but no induced spanning path.
This counts subgraphs, not injections or automorphisms.

Source: Kelly, [Lemma 1, pp. 961–962](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=2), for multiplicities of proper subgraphs. -/
@[expose] public noncomputable def subgraphCopies (G : SimpleGraph V) (U : Finset V)
    (P : SimpleGraph X) : ℕ :=
  ∑ S ∈ U.powersetCard (Fintype.card X),
    Nat.card {J : SimpleGraph S // J ≤ G.induce (S : Set V) ∧ Nonempty (P ≃g J)}

private noncomputable abbrev spanCount (G : SimpleGraph V) (P : SimpleGraph X) :=
  Nat.card {J : SimpleGraph V // J ≤ G ∧ Nonempty (P ≃g J)}
omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] in
private lemma span_transport {G : SimpleGraph V} {H : SimpleGraph W} (i : G ≃g H)
    (P : SimpleGraph X) : spanCount G P = spanCount H P := by
  let e := i.toEquiv; let f := e.simpleGraph
  apply Nat.card_congr; apply Equiv.subtypeEquiv f; intro J
  let iso := (Iso.comap e.symm J).symm
  constructor
  · rintro ⟨le, ⟨g⟩⟩; refine ⟨?_, ⟨g.trans iso⟩⟩; intro x y adj
    exact i.symm.map_rel_iff.mp (le adj)
  · rintro ⟨le, ⟨g⟩⟩; refine ⟨?_, ⟨g.trans iso.symm⟩⟩; intro x y adj
    apply i.map_rel_iff.mp; apply le; exact iso.map_rel_iff.mpr adj

omit [DecidableEq X] in
/-- **Kelly's ordinary subgraph counting identity.** A given copy of the pattern, including
its chosen edge set, survives deletion of exactly those vertices outside its support. In
particular, allowing extra host edges does not change the factor $n-r$.

Source: Kelly, [Lemma 1, pp. 961–962](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=2), double-counting proper subgraphs. -/
public theorem subgraph_counting (G : SimpleGraph V) (P : SimpleGraph X) :
    (∑ x : V, subgraphCopies G (univ.erase x) P) =
      (Fintype.card V - Fintype.card X) * subgraphCopies G univ P := by
  classical
  let L := (univ : Finset V).powersetCard (Fintype.card X)
  have slice (x : V) : (univ.erase x).powersetCard (Fintype.card X) =
      L.filter (fun S => x ∉ S) := by
    ext S; simp only [L, mem_filter, mem_powersetCard, subset_erase, subset_univ, true_and]; tauto
  unfold subgraphCopies; conv_lhs => simp only [slice, sum_filter]
  rw [sum_comm, mul_sum]; apply sum_congr rfl; intro S hS; have size := (mem_powersetCard.mp hS).2
  let K := spanCount (subgraph G S) P
  calc (∑ x : V, if x ∉ S then K else 0) = ∑ _x ∈ univ.filter (fun x => x ∉ S), K :=
         (sum_filter ..).symm
       _ = _ := by
         simp only [sum_const, filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ S),
           card_univ, size, smul_eq_mul]; rfl
omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq X] in
private lemma ordinary_push {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (U : Finset V)
    (P : SimpleGraph X) :
    subgraphCopies G U P = subgraphCopies H (U.image f) P := by
  classical
  unfold subgraphCopies
  have sets : (U.image f).powersetCard (Fintype.card X) =
      (U.powersetCard (Fintype.card X)).image (fun S => S.image f) := by
    ext T; constructor
    · intro h; obtain ⟨sub, card⟩ := mem_powersetCard.mp h
      obtain ⟨S, hS, rfl⟩ := Finset.image_surjOn_powerset (s := U) (f := f) (mem_powerset.mpr sub)
      exact mem_image.mpr ⟨S, mem_powersetCard.mpr ⟨mem_powerset.mp hS, by
        simpa [card_image_of_injective _ f.injective] using card⟩, rfl⟩
    · intro h; obtain ⟨S, hS, rfl⟩ := mem_image.mp h; obtain ⟨sub, card⟩ := mem_powersetCard.mp hS
      exact mem_powersetCard.mpr ⟨image_mono _ sub,
        (card_image_of_injective _ f.injective).trans card⟩
  rw [sets, sum_image (Finset.image_injective f.injective).injOn]; apply sum_congr rfl; intro S _
  exact span_transport ((shape_eq_iff ..).mp (push_shape f S)).some P
omit [Fintype V] [DecidableEq V] [DecidableEq X] in
private lemma ordinary_inside (G : SimpleGraph V) (U : Finset V) (P : SimpleGraph X) :
    subgraphCopies (subgraph G U) univ P = subgraphCopies G U P := by
  classical
  let f := Embedding.induce (G := G) (U : Set V); have eq : univ.image f = U := by ext; simp [f]
  exact (ordinary_push f univ P).trans (congrArg (fun S => subgraphCopies G S P) eq)

omit [DecidableEq X] in
/-- **Every smaller ordinary subgraph count is deck-invariant.** Equal unlabeled decks
determine how often a given smaller graph occurs even when copies need not be induced.
Disconnected patterns and isolated vertices are included.

Source: Kelly, [Lemma 1, pp. 961–962](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=2). -/
public theorem subgraph_counts {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (eq : deck G = deck H) (P : SimpleGraph X)
    (lt : Fintype.card X < Fintype.card V) :
    subgraphCopies G univ P = subgraphCopies H univ P := by
  obtain ⟨e, matchCard⟩ := (deck_eq_iff ..).mp eq
  have per (x : V) : subgraphCopies G (univ.erase x) P = subgraphCopies H (univ.erase (e x)) P := by
    let f := (matchCard x).some; have all : univ.image f.toEmbedding = univ := by
      apply eq_univ_of_forall; intro y; obtain ⟨x, rfl⟩ := f.surjective y
      exact mem_image_of_mem _ (mem_univ _)
    rw [← ordinary_inside G, ← ordinary_inside H, ordinary_push f.toEmbedding, all]
  have sum := Fintype.sum_equiv e (fun x => subgraphCopies G (univ.erase x) P)
    (fun y => subgraphCopies H (univ.erase y) P) per
  rw [subgraph_counting, subgraph_counting, ← Fintype.card_congr e] at sum
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt lt) sum

private def isoCompl {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : Gᶜ ≃g Hᶜ where
  __ := e.toEquiv
  map_rel_iff' := by intro x y; simp [compl_adj, e.injective.eq_iff, e.map_rel_iff]

private lemma del_compl (G : SimpleGraph V) (x : V) : deleted Gᶜ x = (deleted G x)ᶜ := by
  ext a b; change (a.val ≠ b.val ∧ _) ↔ (a ≠ b ∧ _); simp

/-- **Reconstruction when the complement is disconnected.** Complementation commutes with
deleting a vertex. Applying disconnected reconstruction to the complement and then
complementing the resulting isomorphism gives the result for the original graph.

Source: Kelly, [p. 968, final paragraph](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=9), where the graph obtained by reversing adjacency is called the transpose. -/
public theorem disconnected_compl {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (three : 3 ≤ Fintype.card V)
    (nc : ¬Gᶜ.Connected) (eq : deck G = deck H) : Nonempty (G ≃g H) := by
  classical
  obtain ⟨e, matchCard⟩ := (deck_eq_iff ..).mp eq
  have deq : deck Gᶜ = deck Hᶜ := (deck_eq_iff ..).mpr ⟨e, fun x => by
    change Nonempty (deleted Gᶜ x ≃g deleted Hᶜ (e x)); rw [del_compl, del_compl]
    exact ⟨isoCompl (matchCard x).some⟩⟩
  simpa using Nonempty.map isoCompl (disconnected three nc deq)

/-- **Kelly counts through the missing vertex.** For any specified card, subtract its
number of copies from the global proper-pattern count recovered from the full deck. The
result is the number of copies in the original graph containing that card's deleted vertex.
Only the type of that card, not its identification with the other cards, is required.

Source: Kelly, [Lemma 1, pp. 961–962](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=2), including the vertex-incidence conclusion. -/
public theorem through_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (k : Shape)
    (lt : k.1 < Fintype.card V) (x : V) :
    fromCards (deck G) k - incidence (shape (G.induce ((univ.erase x : Finset V) : Set V))) k =
      ((univ : Finset V).powerset.filter
        (fun S : Finset V => x ∈ S ∧ shape (G.induce (S : Set V)) = k)).card := by
  classical
  rw [fromCards_eq G k lt, incidence_eq, inside]
  let P := univ.powerset.filter fun S => shape (subgraph G S) = k
  have out : (univ.erase x).powerset.filter (fun S => shape (subgraph G S) = k) =
      P.filter fun S => x ∉ S := by
    ext S; simp [P, subset_erase, and_comm]
  have ins : univ.powerset.filter (fun S : Finset V => x ∈ S ∧ shape (subgraph G S) = k) =
      P.filter fun S => x ∈ S := by
    ext S; simp [P, and_comm]
  unfold occurrences; rw [out, ins]; change P.card - _= _
  have h := card_filter_add_card_filter_not (s := P) (fun S => x ∈ S); omega

/-- **Deck invariance under graph isomorphism.** A single relabeling of the host transports
the card obtained by deleting $x$ to the card obtained by deleting its image. Thus the
multiset used in the inverse theorem is an invariant of an unlabeled graph.

Source: Kelly, [p. 961](https://msp.org/pjm/1957/7-1/pjm-v7-n1-p14-p.pdf#page=2), for the vertex deletion cards. -/
public theorem deck_congr {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) : deck G = deck H := by
  apply (deck_eq_iff ..).mpr; refine ⟨e.toEquiv, fun x => ⟨e.induce ?_⟩⟩
  have eq : ((univ.erase (e x) : Finset W) : Set W) = e '' ((univ.erase x : Finset V) : Set V) := by
    ext y; obtain ⟨y, rfl⟩ := e.surjective y; simp [e.injective.eq_iff]
  change Set.BijOn e _ (((univ.erase (e x) : Finset W) : Set W)); rw [eq]
  exact e.injective.injOn.bijOn_image

end SimpleGraph.VertexDeck
