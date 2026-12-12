/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-!
# Krausz partitions and line-graph roots

An input vertex is the identity of a root edge. A clique containing that vertex
supplies an endpoint; missing endpoints are supplied privately for that edge.
-/
namespace SimpleGraph.Krausz
open Finset Function
universe u v
variable {V : Type u} {W : Type v} [DecidableEq V] (G : SimpleGraph V)

/-- **Blocks incident to a vertex.** These are the members of the proposed clique family
which contain the given input vertex. Equal blocks are not counted twice.

Source: Le and Pfender, [*Color-line and Proper Color-line Graphs*, Theorem 1(B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2), stating Krausz's criterion. -/
@[expose] public def incident (F : Finset (Finset V)) (x : V) : Finset F :=
  univ.filter fun B => x ∈ B.val

/-- **Krausz clique partition.** Each block is a clique, every edge has both ends in
exactly one block, and each vertex belongs to at most two blocks. There is no requirement
that the cliques be maximal. Empty and singleton blocks may be discarded.

Source: J. Krausz's characterization in Le and Pfender, [Theorem 1(A–B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2). -/
@[expose] public def Partition (F : Finset (Finset V)) : Prop :=
  (∀ B ∈ F, G.IsClique (B : Set V)) ∧
  (∀ ⦃x y⦄, G.Adj x y → ∃! B : F, x ∈ B.val ∧ y ∈ B.val) ∧
  ∀ x, (incident F x).card ≤ 2

/-- **Names of reconstructed root vertices.** A block gives one shared endpoint. If an
input vertex lies in $m$ blocks, it receives $2-m$ fresh endpoints, used only by its own
root edge. A vertex in no block therefore gives an isolated edge, not a loop.

Source: Le and Pfender, [Theorem 1(B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2), for the two-clique incidence limit; the private endpoints implement the reconstruction. -/
public abbrev Node (F : Finset (Finset V)) := ↥F ⊕ (Σ x : V, Fin (2 - (incident F x).card))
/-- **Endpoints determined by block membership.** For each input vertex take its incident
block names and its own fresh endpoint names. Under the incidence cap the result has exactly
two elements, even when the vertex belongs to no block.

Source: Le and Pfender, [Theorem 1(B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2), for the two incidences in Krausz's criterion. -/
@[expose] public def tips (F : Finset (Finset V)) (x : V) : Finset (Node F) :=
  (incident F x).disjSum (univ.map ⟨Sigma.mk x, fun _ _ eq => eq_of_heq (Sigma.mk.inj_iff.mp eq).2⟩)
private lemma in_block {F : Finset (Finset V)} (x : V) (c : F) :
    Sum.inl c ∈ tips F x ↔ x ∈ c.val := by
  unfold tips; exact Finset.inl_mem_disjSum.trans (by simp [incident])
private lemma in_private {F : Finset (Finset V)} (x : V)
    (j : Σ z : V, Fin (2 - (incident F z).card)) :
    Sum.inr j ∈ tips F x ↔ j.1 = x := by
  rcases j with ⟨z, i⟩; rw [tips, inr_mem_disjSum, mem_map]; constructor
  · rintro ⟨a, _, eq⟩; exact (congrArg Sigma.fst eq).symm
  · rintro rfl; exact ⟨i, mem_univ _, rfl⟩
private lemma size_two {F} (h : Partition G F) (x : V) : (tips F x).card = 2 := by
  simp only [tips, card_disjSum, card_map, card_univ, Fintype.card_fin]; have le := h.2.2 x; omega
private noncomputable def pairOf {N : Type*} [DecidableEq N] (T : Finset N)
    (two : T.card = 2) : Sym2 N :=
  let a := (card_eq_two.mp two).choose
  let b := (card_eq_two.mp two).choose_spec.choose
  s(a, b)
private lemma pair_spec {N : Type*} [DecidableEq N] (T : Finset N) (two : T.card = 2) :
    ¬(pairOf T two).IsDiag ∧ (pairOf T two).toFinset = T := by
  obtain ⟨ne, eq⟩ := (card_eq_two.mp two).choose_spec.choose_spec
  exact ⟨Sym2.mk_isDiag_iff.not.mpr ne, (Sym2.toFinset_mk_eq).trans eq.symm⟩

/-- **Edge realizing an input vertex.** Its two distinct endpoints are exactly the blocks
and private endpoints assigned to the vertex. The order in which one obtains the endpoints
from the two-element set is immaterial in `Sym2`.

Source: Le and Pfender, [Theorem 1(A–B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2), for reconstructing a simple line-graph root. -/
public noncomputable def ends {F} (h : Partition G F) (x : V) : Sym2 (Node F) :=
  pairOf (tips F x) (size_two G h x)
private lemma mem_ends {F} (h : Partition G F) (x : V) (n : Node F) :
    n ∈ ends G h x ↔ n ∈ tips F x := by
  rw [← Sym2.mem_toFinset, ends, (pair_spec _ (size_two G h x)).2]
private lemma common {F} (h : Partition G F) {x y} (ne : x ≠ y) (s t : Node F)
    (sx : s ∈ tips F x) (sy : s ∈ tips F y) (tx : t ∈ tips F x) (ty : t ∈ tips F y) : s = t := by
  cases s with
  | inr j => exact (ne (((in_private x j).mp sx).symm.trans ((in_private y j).mp sy))).elim
  | inl c =>
    cases t with
    | inr j => exact (ne (((in_private x j).mp tx).symm.trans ((in_private y j).mp ty))).elim
    | inl d =>
      have cx := (in_block x c).mp sx; have cy := (in_block y c).mp sy
      have adj := h.1 _ c.prop cx cy ne; have one := h.2.1 adj
      exact congrArg Sum.inl (one.unique ⟨cx, cy⟩ ⟨(in_block _ _).mp tx, (in_block _ _).mp ty⟩)
private lemma ends_inj {F} (h : Partition G F) : Injective (ends G h) := by
  intro x y eq; by_contra ne
  have E := congrArg Sym2.toFinset eq; change (pairOf _ _).toFinset = (pairOf _ _).toFinset at E
  rw [(pair_spec _ (size_two G h x)).2, (pair_spec _ (size_two G h y)).2] at E
  obtain ⟨a, b, diff, pair⟩ := card_eq_two.mp (size_two G h x)
  have ha : a ∈ tips F x := by simp [pair]
  have hb : b ∈ tips F x := by simp [pair]
  exact diff (common G h ne a b ha (E ▸ ha) hb (E ▸ hb))

/-- **Simple graph reconstructed from a partition.** Use the distinct pairs of the input
vertices as the entire edge set of the root. The edge-partition condition excludes parallel
root edges, whereas the private endpoint construction excludes loops.

Source: Krausz's theorem as stated by Le and Pfender, [Theorem 1(A–B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2). -/
public noncomputable def root {F} (h : Partition G F) : SimpleGraph (Node F) :=
  fromEdgeSet (Set.range (ends G h))
private lemma edge_range {F} (h : Partition G F) : (root G h).edgeSet = Set.range (ends G h) := by
  rw [root, edgeSet_fromEdgeSet]; ext e; refine ⟨fun p => p.1, ?_⟩
  rintro ⟨x, rfl⟩; exact ⟨⟨_, rfl⟩, (pair_spec _ (size_two G h x)).1⟩
private noncomputable def edgeEquiv {F} (h : Partition G F) : V ≃ (root G h).edgeSet :=
  Equiv.ofBijective
    (fun x => ⟨ends G h x, edge_range G h ▸ ⟨x, rfl⟩⟩)
    ⟨fun x y eq => ends_inj G h (congrArg Subtype.val eq), by
      rintro ⟨e, he⟩; rw [edge_range] at he; obtain ⟨x, rfl⟩ := he; exact ⟨x, rfl⟩⟩

/-- **Reconstruction isomorphism.** The input is isomorphic to Mathlib's actual line graph
of the constructed root. Two distinct input labels meet at the endpoint corresponding to the
unique block containing both of them. No two different labels meet at a private endpoint.

Source: Le and Pfender, [Theorem 1(A–B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2), crediting Krausz. -/
public noncomputable def reconstruction {F} (h : Partition G F) : G ≃g (root G h).lineGraph where
  __ := edgeEquiv G h
  map_rel_iff' := by
    intro x y; rw [lineGraph_adj_iff_exists]; constructor
    · rintro ⟨hne, n, nx, ny⟩; have ne : x ≠ y := fun e => hne (congrArg _ e)
      change n ∈ ends G h x at nx; change n ∈ ends G h y at ny
      rw [mem_ends] at nx ny; cases n with
      | inl b => exact h.1 _ b.prop ((in_block _ _).mp nx) ((in_block _ _).mp ny) ne
      | inr j => exact (ne (((in_private x j).mp nx).symm.trans ((in_private y j).mp ny))).elim
    · intro adj; obtain ⟨b, ⟨xIn, yIn⟩, _⟩ := h.2.1 adj
      exact ⟨(edgeEquiv G h).injective.ne adj.ne, Sum.inl b,
        (mem_ends G h x _).mpr ((in_block _ _).mpr xIn),
        (mem_ends G h y _).mpr ((in_block _ _).mpr yIn)⟩

variable [Fintype V]
private def star [DecidableEq W] (H : SimpleGraph W) (e : G ≃g H.lineGraph) (w : W) :=
  univ.filter (fun x : V => w ∈ (e x).val)
omit [DecidableEq V] in
private lemma star_mem [DecidableEq W] (H : SimpleGraph W) (e : G ≃g H.lineGraph) (w : W) (x : V) :
    x ∈ star G H e w ↔ w ∈ (e x).val := by simp [star]
private lemma stars_partition [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (e : G ≃g H.lineGraph) :
    Partition G (univ.image (star G H e)) := by
  classical
  let F := univ.image (star G H e)
  refine ⟨?_, ?_, ?_⟩
  · rintro B hB x hx y hy ne; obtain ⟨w, _, rfl⟩ := mem_image.mp hB
    exact e.map_rel_iff.mp (lineGraph_adj_iff_exists.mpr
      ⟨e.injective.ne ne, w, (star_mem ..).mp hx, (star_mem ..).mp hy⟩)
  · intro x y xy; obtain ⟨ne, w, wx, wy⟩ := lineGraph_adj_iff_exists.mp (e.map_rel_iff.mpr xy)
    refine ⟨⟨_, mem_image_of_mem _ (mem_univ w)⟩, ⟨(star_mem ..).mpr wx, (star_mem ..).mpr wy⟩, ?_⟩
    rintro ⟨B, hB⟩ ⟨hx, hy⟩; obtain ⟨v, _, rfl⟩ := mem_image.mp hB
    have vx := (star_mem ..).mp hx; have vy := (star_mem ..).mp hy
    have eq : v = w := by
      by_contra diff; exact ne (Subtype.ext (Sym2.eq_of_ne_mem diff vx wx vy wy))
    exact Subtype.ext (congrArg (star G H e) eq)
  · intro x
    have sub : (incident F x).image Subtype.val ⊆ (e x).val.toFinset.image (star G H e) := by
      intro B hb; obtain ⟨⟨_, inF⟩, hi, rfl⟩ := mem_image.mp hb
      obtain ⟨w, _, rfl⟩ := mem_image.mp inF
      exact mem_image.mpr ⟨w, Sym2.mem_toFinset.mpr ((star_mem ..).mp (mem_filter.mp hi).2), rfl⟩
    calc (incident F x).card = ((incident F x).image Subtype.val).card :=
           (card_image_of_injective _ Subtype.val_injective).symm
         _ ≤ _ := card_le_card sub
         _ ≤ (e x).val.toFinset.card := card_image_le
         _ = 2 := Sym2.card_toFinset_of_not_isDiag _ (H.not_isDiag_of_mem_edgeSet (e x).prop)

/-- **Krausz's line-graph recognition theorem.** A finite simple graph is a line graph,
in the existing sense of an isomorphism to the line graph of a finite numbered simple root,
if and only if its edges have a clique partition in which a vertex occurs at most twice.
Neither connectedness nor a lower bound on the number of edges is required.

Source: J. Krausz (1943), as stated by Van Bang Le and Florian Pfender, [*Color-line and Proper Color-line Graphs*, Theorem 1(A–B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2). -/
public theorem recognition : MetaMathlibExt.SimpleGraph.IsLineGraph G ↔ ∃ F, Partition G F := by
  constructor
  · rintro ⟨k, H, ⟨e⟩⟩; exact ⟨_, stars_partition G H e⟩
  · rintro ⟨F, h⟩; let e := Fintype.equivFin (Node F)
    exact ⟨_, (root G h).map e, ⟨(reconstruction G h).trans (Iso.map e (root G h)).lineGraph⟩⟩

/-- **Exact order of the root of a given partition.** Count one vertex for each block and
one for each missing incidence at an input vertex. In particular an isolated vertex of the
input contributes two private endpoints when all blocks have at least two members.

Source: the incidence construction for Krausz's criterion, Le and Pfender, [Theorem 1(B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2); counting the constructed endpoints. -/
public theorem root_order (F : Finset (Finset V)) :
    Fintype.card (Node F) = F.card + ∑ x : V, (2 - (incident F x).card) := by
  simp [Node, Fintype.card_sum, Fintype.card_sigma]

/-- **Reduced Krausz family.** Discard every block of size less than two. Such a block
covers no input edge. Removing it does not invalidate an existing partition.

Source: Le and Pfender, [Theorem 1(B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2), which requires coverage of edges, not of isolated vertices. -/
@[expose] public def reduced (F : Finset (Finset V)) := F.filter fun B => 2 ≤ B.card
omit [Fintype V] in
/-- **Reduction preserves a partition.** Every edge-covering block has two distinct members,
so it survives the reduction. Every vertex is now incident only to nontrivial blocks.

Source: Le and Pfender, [Theorem 1(B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2), for the clique partition. -/
public theorem reduce {F} (h : Partition G F) : Partition G (reduced F) := by
  let forget (b : ↥(reduced F)) : ↥F := ⟨b.val, (mem_filter.mp b.prop).1⟩
  have inj : Injective forget := fun x y eq => Subtype.ext (congrArg (fun t : F => t.val) eq)
  refine ⟨fun b hb => h.1 b (mem_filter.mp hb).1, ?_, ?_⟩
  · intro x y xy; obtain ⟨b, ⟨bx, by'⟩, one⟩ := h.2.1 xy
    have two := Finset.one_lt_card.mpr ⟨x, bx, y, by', xy.ne⟩
    refine ⟨⟨b.val, mem_filter.mpr ⟨b.prop, two⟩⟩, ⟨bx, by'⟩, ?_⟩
    intro c hc; exact Subtype.ext (congrArg (fun t : F => t.val) (one (forget c) hc))
  · intro x; apply le_trans _ (h.2.2 x)
    exact card_le_card_of_injOn forget
      (fun _ hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩) inj.injOn

/-- **Incidences in the reconstructed root.** The labels touching the node for a block
are exactly its members. A fresh node is incident only to its owner's edge. Thus if the
family is reduced, all and only its block nodes have at least two incident edge labels.

Source: Le and Pfender, [Theorem 1(B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2), for root reconstruction from cliques. -/
public theorem stars {F} (h : Partition G F) :
    (∀ B : F, univ.filter (fun x => (Sum.inl B : Node F) ∈ ends G h x) = B.val) ∧
    (∀ x (i : Fin (2 - (incident F x).card)),
      univ.filter (fun y => (Sum.inr ⟨x, i⟩ : Node F) ∈ ends G h y) = {x}) := by
  constructor
  · intro B; ext x; simp only [mem_filter, mem_univ, true_and, mem_ends, in_block]
  · intro x i; ext y; simp [mem_ends, in_private, eq_comm]

/-- **Finite clique-partition checker.** Test all claimed blocks, the multiplicity of
each input edge, and the incidence cap at every vertex. This checks a supplied certificate
without guessing or trusting a root.

Source: Krausz's criterion in Le and Pfender, [Theorem 1(B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2). -/
@[expose] public def check [DecidableRel G.Adj] (F : Finset (Finset V)) : Bool :=
  decide ((∀ B ∈ F, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) ∧
    (∀ x y, G.Adj x y → ((incident F x).filter fun c => y ∈ c.val).card = 1) ∧
    ∀ x, (incident F x).card ≤ 2)

/-- **Correctness of the finite checker.** Acceptance is equivalent to the clique, edge
partition, and vertex-incidence conditions used by the reconstruction theorem.

Source: Le and Pfender, [Theorem 1(A–B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2). -/
public theorem check_spec [DecidableRel G.Adj] (F : Finset (Finset V)) :
    check G F = true ↔ Partition G F := by
  unfold check; rw [decide_eq_true_eq]
  simp only [card_eq_one_iff_existsUnique, mem_filter, incident, mem_univ, true_and]
  constructor
  · rintro ⟨cl, edges, cap⟩
    exact ⟨fun B hb _ hx _ hy ne => cl B hb _ hx _ hy ne, fun {x y} => edges x y, cap⟩
  · rintro ⟨cl, edges, cap⟩
    exact ⟨fun B hb _ hx _ hy ne => cl B hb hx hy ne, fun _ _ h => edges h, cap⟩

/-- **Canonical star family of a root.** For each root vertex collect the input edge labels
incident to it, retaining only stars of size at least two. Isolated vertices and leaves do
not give blocks. Every edge of the line graph belongs to the star at its unique common end.

Source: Le and Pfender, [Theorem 1(A–B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2), for Krausz’s criterion; the proof of Theorem 3 on pp. 4–5 explicitly uses the endpoint stars. -/
public def starFamily [Fintype W] [DecidableEq W] (H : SimpleGraph W) (e : G ≃g H.lineGraph) :
    Finset (Finset V) :=
  reduced (univ.image (star G H e))

/-- **Star extraction always gives a Krausz partition.** Nontrivial stars suffice even if
the root includes isolated vertices or isolated edges.

Source: Krausz's characterization in Le and Pfender, [Theorem 1(B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2). -/
public theorem star_partition [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (e : G ≃g H.lineGraph) : Partition G (starFamily G H e) :=
  reduce G (stars_partition G H e)
private lemma extracted_star {F} (h : Partition G F) (n : Node F) :
    star G (root G h) (reconstruction G h) n = univ.filter fun x => n ∈ ends G h x := rfl

/-- **Recovering the certificate from its root.** Extracting the nontrivial stars of the
reconstructed root gives exactly the original blocks of size at least two. Thus reconstructing
a reduced partition loses neither a block nor an edge label.

Source: Le and Pfender, [Theorem 1(A–B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2), for Krausz's incidence correspondence. -/
public theorem round_trip {F} (h : Partition G F) :
    starFamily G (root G h) (reconstruction G h) = reduced F := by
  classical
  ext B; simp only [starFamily, reduced, mem_filter, mem_image, mem_univ, true_and]; constructor
  · rintro ⟨⟨b | ⟨x, i⟩, rfl⟩, two⟩
    · rw [extracted_star, (stars G h).1] at two ⊢; exact ⟨b.prop, two⟩
    · rw [extracted_star, (stars G h).2, card_singleton] at two; omega
  · rintro ⟨inF, two⟩; exact ⟨⟨Sum.inl ⟨B, inF⟩, (stars G h).1 _⟩, two⟩

private lemma double_count {I J : Type*} [Fintype I] [Fintype J] (r : I → J → Prop)
    [DecidableRel r] :
    (∑ i, (univ.filter (r i)).card) = ∑ j, (univ.filter (fun i => r i j)).card := by
  classical simp only [card_filter]; exact sum_comm
private lemma inc_sum (F : Finset (Finset V)) :
    (∑ x : V, (incident F x).card) = ∑ b : F, b.val.card := by
  unfold incident; rw [double_count]; simp
omit [DecidableEq V] in
private lemma star_sum [Fintype W] [DecidableEq W] (H : SimpleGraph W) (e : G ≃g H.lineGraph) :
    ∑ w, (star G H e w).card = 2 * Fintype.card V := by
  unfold star; rw [double_count]; calc
    (∑ x : V, (univ.filter fun w => w ∈ (e x).val).card) = ∑ _x : V, 2 := by
      apply sum_congr rfl; intro x _
      have eq : (univ.filter (fun w => w ∈ (e x).val)) = (e x).val.toFinset := by ext; simp
      rw [eq]; exact Sym2.card_toFinset_of_not_isDiag _ (H.not_isDiag_of_mem_edgeSet (e x).prop)
    _ = _ := by simp [mul_comm]
omit [DecidableEq V] in
private lemma star_separate [DecidableEq W] (H : SimpleGraph W) (e : G ≃g H.lineGraph) {v w : W}
    (many : 2 ≤ (star G H e v).card) (eq : star G H e v = star G H e w) : v = w := by
  by_contra ne; obtain ⟨x, hx, y, hy, diff⟩ := one_lt_card.mp many
  have vx := (star_mem G H e v x).mp hx; have vy := (star_mem G H e v y).mp hy
  rw [eq] at hx hy; have wx := (star_mem ..).mp hx; have wy := (star_mem ..).mp hy
  exact diff (e.injective (Subtype.ext (Sym2.eq_of_ne_mem ne vx wx vy wy)))

/-- **Root-order balance.** Start with two endpoints per input label; a nonempty block of
size $k$ saves $k-1$ vertices by sharing a single endpoint. Written without subtraction,
the root order plus the total block sizes equals twice the number of labels plus the
number of blocks. This identity also handles redundant empty and singleton blocks.

Source: Le and Pfender, [Theorem 1(A–B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2); this double-counts the incidences of the Krausz family. -/
public theorem order_balance {F} (h : Partition G F) :
    Fintype.card (Node F) + ∑ B ∈ F, B.card = 2 * Fintype.card V + F.card := by
  rw [root_order, ← sum_coe_sort F, ← inc_sum]
  have sum := sum_add_distrib (s := (univ : Finset V))
    (f := fun x => 2 - (incident F x).card) (g := fun x => (incident F x).card)
  have point (x) : 2 - (incident F x).card + (incident F x).card = 2 := Nat.sub_add_cancel (h.2.2 x)
  simp only [point, sum_const, card_univ, smul_eq_mul] at sum; omega

/-- **Number of occupied vertices of any root.** Reconstructing the reduced star partition
of any root gives exactly as many vertices as the original root has *nonisolated* vertices.
Thus the star sizes determine this order even for disconnected graphs with isolated edges;
arbitrarily many isolated root vertices have no effect on the line graph.

Source: Krausz's star description in Le and Pfender, [Theorem 1(A–B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2); this is an order consequence for the labeled root. -/
public theorem occupied_order [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (e : G ≃g H.lineGraph) :
    Fintype.card (Node (starFamily G H e)) =
      (univ.filter fun w => ∃ x : V, w ∈ (e x).val).card := by
  classical
  let F := starFamily G H e; let k (w : W) := (star G H e w).card
  let B := univ.filter fun w => 2 ≤ k w; let A := univ.filter fun w => ∃ x : V, w ∈ (e x).val
  have image : B.image (star G H e) = F := by
    ext b; simp only [B, F, starFamily, reduced, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, rfl⟩, hw⟩
    · rintro ⟨⟨w, rfl⟩, two⟩; exact ⟨w, two, rfl⟩
  have inj : Set.InjOn (star G H e) (B : Set W) :=
    fun _ hw _ _ eq => star_separate G H e (mem_filter.mp hw).2 eq
  have counts : F.card = B.card := image ▸ card_image_of_injOn inj
  have sizes : (∑ b ∈ F, b.card) = ∑ w ∈ B, k w := by rw [← image, sum_image inj]
  have non (w) : (∃ x, w ∈ (e x).val) ↔ 0 < k w := by simp [k, star, card_pos, Finset.Nonempty]
  have decomp : (∑ w, k w) + B.card = (∑ w ∈ B, k w) + A.card := by
    change _ + (univ.filter (fun w => 2 ≤ k w)).card =
      (∑ w ∈ univ.filter (fun w => 2 ≤ k w), k w) + (univ.filter _).card
    rw [sum_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro w _
    by_cases hw : ∃ x, w ∈ (e x).val
    · have pos := (non w).mp hw; simp only [ite_eq_left hw]; split_ifs <;> omega
    · have pos := (non w).not.mp hw; simp only [ite_eq_right hw]; split_ifs <;> omega
  have balance := order_balance G (star_partition G H e)
  change Fintype.card (Node F) + (∑ b ∈ F, b.card) = 2 * Fintype.card V + F.card at balance
  rw [sizes, counts, ← star_sum G H e] at balance
  change Fintype.card (Node F) = A.card
  change Fintype.card (Node F) + (∑ w ∈ B, k w) = (∑ w, k w) + B.card at balance; omega

omit [Fintype V] [DecidableEq V] in
private lemma used_iff (H : SimpleGraph W) (e : G ≃g H.lineGraph) (w : W) :
    (∃ x : V, w ∈ (e x).val) ↔ ∃ z, H.Adj w z := by
  constructor
  · rintro ⟨x, hx⟩; obtain ⟨z, k⟩ := Sym2.mem_iff_exists.mp hx
    exact ⟨z, H.mem_edgeSet.mp (k ▸ (e x).prop)⟩
  · rintro ⟨z, adj⟩; let a : H.edgeSet := ⟨s(w, z), adj⟩
    exact ⟨e.symm a, by rw [e.apply_symm_apply]; exact Sym2.mem_mk_left ..⟩
omit [Fintype V] in
private lemma all_used {F} (h : Partition G F) (size : ∀ c ∈ F, 2 ≤ c.card) (w : Node F) :
    ∃ z, (root G h).Adj w z := by
  apply (used_iff G _ (reconstruction G h) _).mp
  cases w with
  | inl c =>
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have := size _ c.prop; omega : 0 < c.val.card)
    exact ⟨x, (mem_ends G h _ _).mpr ((in_block ..).mpr hx)⟩
  | inr j => exact ⟨j.1, (mem_ends G h _ _).mpr ((in_private ..).mpr rfl)⟩

/-- **Executable root adjacency.** Distinct proposed root vertices are adjacent exactly
when one input label carries both endpoints. This finite graph can be computed without
extracting an ordered pair from any unordered set or deciding an existence of isomorphisms.

Source: Le and Pfender, [Theorem 1(A–B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2), for the endpoint reconstruction from a Krausz partition. -/
@[expose] public def rootOf (F : Finset (Finset V)) : SimpleGraph (Node F) where
  Adj i j := i ≠ j ∧ ∃ x : V, i ∈ tips F x ∧ j ∈ tips F x
  symm.symm _ _ := fun ⟨ne, x, a, b⟩ => ⟨ne.symm, x, b, a⟩
  loopless.irrefl _ := fun h => h.1 rfl
public instance rootOfDecidable (F : Finset (Finset V)) : DecidableRel (rootOf F).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ ∃ x : V, _ ∈ tips F x ∧ _ ∈ tips F x))

omit [Fintype V] in
/-- **The computed root realizes a valid certificate.** The finite adjacency construction
is the same simple graph as the one whose edge set consists of the reconstructed pairs.

Source: Le and Pfender, [Theorem 1(A–B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2). -/
public theorem rootOf_eq {F} (h : Partition G F) : rootOf F = root G h := by
  ext i j; change (i ≠ j ∧ ∃ x, i ∈ tips F x ∧ j ∈ tips F x) ↔ _
  rw [← mem_edgeSet, edge_range]; constructor
  · rintro ⟨ne, x, ix, jx⟩
    exact ⟨x, (Sym2.mem_and_mem_iff ne).mp
      ⟨(mem_ends G h x i).mpr ix, (mem_ends G h x j).mpr jx⟩⟩
  · rintro ⟨x, eq⟩
    refine ⟨fun ij => (pair_spec _ (size_two G h x)).1 (by
      change (ends G h x).IsDiag; rw [eq, Sym2.mk_isDiag_iff]; exact ij), x, ?_, ?_⟩
    · apply (mem_ends G h _ _).mp; rw [eq]; exact Sym2.mem_mk_left ..
    · apply (mem_ends G h _ _).mp; rw [eq]; exact Sym2.mem_mk_right ..

/-- **Finite search through reduced Krausz certificates.** First form the nontrivial
cliques, then test subfamilies of those cliques. No family is assumed to contain just
maximal cliques. This is an exhaustive finite recognizer, not a linear-time algorithm.

Source: Le and Pfender, [Theorem 1(B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2), for the certificate predicate being searched. -/
@[expose] public def certificates [DecidableRel G.Adj] : Finset (Finset (Finset V)) :=
  let cliques := (univ : Finset V).powerset.filter fun B =>
    2 ≤ B.card ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y
  cliques.powerset.filter fun F => check G F = true
private lemma cert_mem [DecidableRel G.Adj] (F : Finset (Finset V)) :
    F ∈ certificates G ↔ Partition G F ∧ ∀ B ∈ F, 2 ≤ B.card := by
  unfold certificates; dsimp only; rw [mem_filter, mem_powerset, check_spec]; constructor
  · rintro ⟨sub, h⟩; exact ⟨h, fun B hb => (mem_filter.mp (sub hb)).2.1⟩
  · rintro ⟨h, size⟩
    exact ⟨fun B hb => mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), size _ hb,
       fun _ hx _ hy ne => h.1 _ hb hx hy ne⟩, h⟩

/-- **Finite line-graph decision procedure.** Returns true if and only if a reduced
clique-partition certificate exists. The order or representation of the cliques is irrelevant.

Source: Krausz's criterion, Le and Pfender, [Theorem 1(B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2). -/
@[expose] public def recognize [DecidableRel G.Adj] := decide (certificates G).Nonempty

/-- **Correctness of line-graph recognition.** A positive result certifies an actual
finite simple root isomorphism. A negative result rules out all finite simple roots.

Source: Le and Pfender, [Theorem 1(A–B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2). -/
public theorem recognize_spec [DecidableRel G.Adj] :
    recognize G = true ↔ MetaMathlibExt.SimpleGraph.IsLineGraph G := by
  rw [recognize, decide_eq_true_eq, recognition]; constructor
  · rintro ⟨F, hF⟩; exact ⟨F, ((cert_mem G F).mp hF).1⟩
  · rintro ⟨F, h⟩
    exact ⟨reduced F, (cert_mem G _).mpr ⟨reduce G h, fun _ hb => (mem_filter.mp hb).2⟩⟩

/-- **Spectrum of root orders after excluding isolated root vertices.** For each passing
reduced family return its block count plus the number of missing incidences. Different
partitions, including those of a triangle, are allowed to give different orders.

Source: Le and Pfender, [Theorem 1(B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2); the order enumeration follows from the incidence construction. -/
@[expose] public def orders [DecidableRel G.Adj] : Finset ℕ := (certificates G).image fun F =>
  F.card + ∑ x : V, (2 - (incident F x).card)

/-- **Exact root-order spectrum.** An order occurs in the computed set if and only if
the graph is the line graph of a simple root of precisely that order which has no isolated
vertices. This counts *possible vertex counts*, not isomorphism classes. Allowing isolates
would also allow padding to arbitrary larger orders.

Source: Krausz's characterization, Le and Pfender, [Theorem 1(A–B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2), here keeping track of the nonisolated root vertices. -/
public theorem orders_spec [DecidableRel G.Adj] (n : ℕ) : n ∈ orders G ↔
    ∃ H : SimpleGraph (Fin n), Nonempty (G ≃g H.lineGraph) ∧ ∀ w, ∃ z, H.Adj w z := by
  classical
  constructor
  · intro hn; obtain ⟨F, hF, rfl⟩ := mem_image.mp hn; obtain ⟨h, size⟩ := (cert_mem G _).mp hF
    let e := Fintype.equivFinOfCardEq (root_order (V := V) F)
    let iso := Iso.map e (root G h)
    refine ⟨_, ⟨(reconstruction G h).trans iso.lineGraph⟩, ?_⟩
    intro w; obtain ⟨x, rfl⟩ := iso.surjective w
    obtain ⟨y, adj⟩ := all_used G h size x; exact ⟨iso y, iso.map_rel_iff.mpr adj⟩
  · rintro ⟨H, ⟨e⟩, used⟩; let F := starFamily G H e
    refine mem_image.mpr ⟨F, (cert_mem G _).mpr
      ⟨star_partition .., fun _ hb => (mem_filter.mp hb).2⟩, ?_⟩
    rw [← root_order, occupied_order]
    have all : (univ.filter fun w => ∃ x, w ∈ (e x).val) = univ :=
      filter_true_of_mem fun w _ => (used_iff G H e w).mpr (used w)
    simp [all]

private lemma leaf_count [Fintype W] [DecidableEq W] (H : SimpleGraph W) (e : G ≃g H.lineGraph)
    (x : V) :
    (univ.filter (fun w => star G H e w = {x})).card =
      2 - (incident (starFamily G H e) x).card := by
  classical
  let t := (e x).val.toFinset; let F := starFamily G H e
  let big := t.filter fun w => 2 ≤ (star G H e w).card
  have toF (w : W) (large : 2 ≤ (star G H e w).card) : star G H e w ∈ F :=
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), large⟩
  have image : big.image (star G H e) = (incident F x).image Subtype.val := by
    ext B; constructor
    · intro h; obtain ⟨w, hw, rfl⟩ := mem_image.mp h; obtain ⟨mem, two⟩ := mem_filter.mp hw
      refine mem_image.mpr ⟨⟨_, toF w two⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      exact (star_mem ..).mpr (Sym2.mem_toFinset.mp mem)
    · intro h; obtain ⟨⟨b, hb⟩, mem, rfl⟩ := mem_image.mp h; obtain ⟨orig, two⟩ := mem_filter.mp hb
      obtain ⟨w, _, rfl⟩ := mem_image.mp orig
      exact mem_image.mpr ⟨w, mem_filter.mpr
        ⟨Sym2.mem_toFinset.mpr ((star_mem ..).mp (mem_filter.mp mem).2), two⟩, rfl⟩
  have bc := congrArg Finset.card image
  rw [card_image_of_injOn (fun i hi j _ eq => star_separate G H e (mem_filter.mp hi).2 eq),
    card_image_of_injective _ Subtype.val_injective] at bc
  have eq : univ.filter (fun w => star G H e w = {x}) = t \ big := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, big, mem_filter, t, Sym2.mem_toFinset]
    constructor
    · intro k; have wx : x ∈ star G H e w := k ▸ mem_singleton_self x
      exact ⟨(star_mem ..).mp wx, fun h => by rw [k, card_singleton] at h; omega⟩
    · rintro ⟨wx, h⟩; have sz : (star G H e w).card ≤ 1 := by by_contra! low; exact h ⟨wx, low⟩
      have hx := (star_mem G H e w x).mpr wx
      ext y
      exact ⟨fun hy => mem_singleton.mpr ((card_le_one.mp sz) _ hy _ hx),
        fun hy => (mem_singleton.mp hy) ▸ hx⟩
  rw [eq, card_sdiff_of_subset (filter_subset ..), bc,
    Sym2.card_toFinset_of_not_isDiag _ (H.not_isDiag_of_mem_edgeSet (e x).prop)]

private lemma profile [Fintype W] [DecidableEq W] (H : SimpleGraph W) (e : G ≃g H.lineGraph)
    (used : ∀ w, ∃ z, H.Adj w z) (B : Finset V) :
    (univ.filter (fun w => star G H e w = B)).card =
      if 2 ≤ B.card then (if B ∈ starFamily G H e then 1 else 0)
      else ∑ x ∈ B, (2 - (incident (starFamily G H e) x).card) := by
  classical
  by_cases big : 2 ≤ B.card
  · rw [ite_eq_left big]; split_ifs with existsB
    · obtain ⟨orig, _⟩ := mem_filter.mp existsB; obtain ⟨w, _, rfl⟩ := mem_image.mp orig
      have eq : (univ.filter fun i => star G H e i = star G H e w) = {w} := by
        ext z; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun k => (star_separate G H e big k.symm).symm, fun k => k ▸ rfl⟩
      rw [eq, card_singleton]
    · apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro i hi
      obtain ⟨_, rfl⟩ := mem_filter.mp hi
      exact existsB (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i), big⟩)
  · rw [ite_eq_right big]; by_cases empty : B=∅
    · subst B; rw [sum_empty]; apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro w hw; obtain ⟨x, mem⟩ := (used_iff G H e w).mpr (used w)
      have hx := (star_mem ..).mpr mem
      rw [(mem_filter.mp hw).2] at hx; exact notMem_empty _ hx
    · obtain ⟨x, rfl⟩ := card_eq_one.mp (by
        have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty); omega : B.card = 1)
      rw [leaf_count, sum_singleton]

/-- **Classification of roots with a fixed edge labeling.** Two roots without isolated
vertices give the same reduced Krausz family exactly when there is a graph isomorphism
of the roots preserving both endpoint incidences of every named input edge. In particular,
reduced families classify roots up to this label-preserving notion, not up to unrestricted
graph isomorphism or uniqueness of the vertex map on an isolated edge.

Source: Krausz's criterion in Le and Pfender, [Theorem 1(A–B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2); this follows by reconstructing the nontrivial stars and counting the remaining leaf stars per label. -/
public theorem classify {Z : Type*} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]
    (H : SimpleGraph W) (J : SimpleGraph Z) (e : G ≃g H.lineGraph) (g : G ≃g J.lineGraph)
    (usedH : ∀ w, ∃ z, H.Adj w z) (usedJ : ∀ w, ∃ z, J.Adj w z) :
    starFamily G H e = starFamily G J g ↔ ∃ f : H ≃g J, ∀ w x, w ∈ (e x).val ↔ f w ∈ (g x).val := by
  classical
  constructor
  · intro eq
    have count (B : Finset V) : Fintype.card {w // star G H e w = B} =
        Fintype.card {w // star G J g w = B} := by
      rw [Fintype.card_subtype, Fintype.card_subtype, profile G H e usedH, profile G J g usedJ, eq]
    let f : W ≃ Z := (Equiv.sigmaFiberEquiv (star G H e)).symm.trans
      ((Equiv.sigmaCongrRight fun B => Fintype.equivOfCardEq (count B)).trans
        (Equiv.sigmaFiberEquiv (star G J g)))
    have matchStar (w : W) : star G J g (f w) = star G H e w := by
      exact ((Fintype.equivOfCardEq (count (star G H e w))) ⟨w, rfl⟩).prop
    have mem (w : W) (x : V) : w ∈ (e x).val ↔ f w ∈ (g x).val := by
      rw [← star_mem G H e, ← star_mem G J g, matchStar]
    refine ⟨⟨f, ?_⟩, mem⟩; intro a b; constructor
    · intro adj; let z : J.edgeSet := ⟨s(f a, f b), adj⟩; let x := g.symm z
      have edge : (g x).val = s(f a, f b) := congrArg Subtype.val (g.apply_symm_apply z)
      have ha := (mem a x).mpr (edge ▸ Sym2.mem_mk_left ..)
      have hb := (mem b x).mpr (edge ▸ Sym2.mem_mk_right ..)
      have k := (Sym2.mem_and_mem_iff (f.injective.ne_iff.mp adj.ne)).mp ⟨ha, hb⟩
      exact H.mem_edgeSet.mp (k ▸ (e x).prop)
    · intro adj; let z : H.edgeSet := ⟨s(a, b), adj⟩; let x := e.symm z
      have edge : (e x).val = s(a, b) := congrArg Subtype.val (e.apply_symm_apply z)
      have ha := (mem a x).mp (edge ▸ Sym2.mem_mk_left ..)
      have hb := (mem b x).mp (edge ▸ Sym2.mem_mk_right ..)
      have k := (Sym2.mem_and_mem_iff (f.injective.ne adj.ne)).mp ⟨ha, hb⟩
      exact J.mem_edgeSet.mp (k ▸ (g x).prop)
  · rintro ⟨f, mem⟩; unfold starFamily; congr 1; ext B; simp only [mem_image, mem_univ, true_and]
    have k (w : W) : star G H e w = star G J g (f w) := by
      ext x; exact (star_mem ..).trans ((mem w x).trans (star_mem ..).symm)
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨_, (k w).symm⟩
    · rintro ⟨z, rfl⟩; obtain ⟨w, rfl⟩ := f.surjective z; exact ⟨_, k w⟩

omit [Fintype V] in
private lemma incident_three {F} (h : Partition G F) {x : V} {p q r : F}
    (pIn : x ∈ p.val) (qIn : x ∈ q.val)
    (rIn : x ∈ r.val) (diff : p ≠ q) : r = p ∨ r = q := by
  by_contra! no
  have sub : {r, p, q} ⊆ incident F x := by
    intro B hB; simp only [mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl | rfl <;> apply mem_filter.mpr <;> exact ⟨mem_univ _, by assumption⟩
  have le := card_le_card sub
  rw [card_insert_of_notMem (by simp [no]), card_pair diff] at le; have cap := h.2.2 x; omega
omit [Fintype V] in
private lemma sameBlock {F} (h : Partition G F) {p q : F} {x y : V} (ne : x ≠ y)
    (px : x ∈ p.val) (py : y ∈ p.val) (qx : x ∈ q.val) (qy : y ∈ q.val) : p = q :=
  (h.2.1 (h.1 _ p.prop px py ne)).unique ⟨px, py⟩ ⟨qx, qy⟩

omit [Fintype V] in
/-- **A clique of order at least four lies in one Krausz block.** In any valid partition
all edges of such a clique are covered by the same block. This need not hold for a triangle:
its three pairs may be covered separately. The containment can therefore be used as a
necessary condition on any proposed root, without demanding that all its blocks be maximal.

Source: the two-incidence condition of Krausz in Le and Pfender, [Theorem 1(B), p. 2](https://arxiv.org/pdf/1511.01025v1#page=2); the order-four consequence is derived here. -/
public theorem large_clique {F} (h : Partition G F) {K : Finset V} (cl : G.IsClique (K : Set V))
    (four : 4 ≤ K.card) :
    ∃! B : F, K ⊆ B.val := by
  classical
  obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
  obtain ⟨B, ⟨bx, by'⟩, _⟩ := h.2.1 (cl hx hy xy)
  by_cases all : K ⊆ B.val
  · exact ⟨B, all, fun D hd => sameBlock G h xy (hd hx) (hd hy) bx by'⟩
  · obtain ⟨z, hz, zb⟩ := Finset.not_subset.mp all
    have xz : x ≠ z := fun k => zb (k ▸ bx); have yz : y ≠ z := fun k => zb (k ▸ by')
    obtain ⟨X, ⟨xx, xz'⟩, _⟩ := h.2.1 (cl hx hz xz)
    obtain ⟨Y, ⟨yy, yz'⟩, _⟩ := h.2.1 (cl hy hz yz)
    have bX : B ≠ X := fun k => zb (k ▸ xz'); have bY : B ≠ Y := fun k => zb (k ▸ yz')
    have XY : X ≠ Y := by intro eq; subst Y; exact bX (sameBlock G h xy bx by' xx yy)
    -- These three vertices use three distinct blocks. No fourth member of the clique
    -- can meet all three of them without covering some pair twice.
    have bound : K ⊆ {x, y, z} := by
      intro w hw; by_contra hn
      simp only [mem_insert, mem_singleton, not_or] at hn
      obtain ⟨P, ⟨px, pw⟩, _⟩ := h.2.1 (cl hx hw (Ne.symm hn.1))
      obtain ⟨Q, ⟨qy, qw⟩, _⟩ := h.2.1 (cl hy hw (Ne.symm hn.2.1))
      obtain ⟨R, ⟨rz, rw'⟩, _⟩ := h.2.1 (cl hz hw (Ne.symm hn.2.2))
      have cp := incident_three G h bx xx px bX
      have cq := incident_three G h by' yy qy bY
      have cr := incident_three G h xz' yz' rz XY
      have bNotX : ¬(w ∈ B.val ∧ w ∈ X.val) := fun k => bX (sameBlock G h hn.1 k.1 bx k.2 xx)
      have bNotY : ¬(w ∈ B.val ∧ w ∈ Y.val) := fun k => bY (sameBlock G h hn.2.1 k.1 by' k.2 yy)
      have xNotY : ¬(w ∈ X.val ∧ w ∈ Y.val) := fun k => XY (sameBlock G h hn.2.2 k.1 xz' k.2 yz')
      rcases cp with rfl | rfl <;> rcases cq with rfl | rfl <;> rcases cr with rfl | rfl <;> tauto
    have small :=
      (card_le_card bound).trans (Finset.card_le_three (a := x) (b := y) (c := z)); omega

end SimpleGraph.Krausz
