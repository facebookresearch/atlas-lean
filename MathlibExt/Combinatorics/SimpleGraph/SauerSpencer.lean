/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm

/-!
# Sauer–Spencer graph packing

Choose a bijection minimizing the number of edge conflicts. At an endpoint of a conflict, the
two possible orders of a mixed-color walk of length two forbid at most the product of the two
maximum degrees each. Both sets contain the starting vertex, leaving room to exclude the other
endpoint and still find a transposition that removes the conflict.
-/

namespace SimpleGraph

open Finset

variable {V W : Type*} [Fintype V] [Fintype W]

private def links (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableEq V]
    (x : V) : Finset V := (G.neighborFinset x).biUnion fun t => H.neighborFinset t

private lemma mem_links {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableEq V] {x z : V} : z ∈ links G H x ↔ ∃ t, G.Adj x t ∧ H.Adj t z := by
  simp [links]

private lemma card_links (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableEq V] (x : V) : (links G H x).card ≤ G.maxDegree * H.maxDegree := by
  calc
    _ ≤ (G.neighborFinset x).card * H.maxDegree := card_biUnion_le_card_mul _ _ _
      fun t _ => by simpa only [card_neighborFinset_eq_degree] using H.degree_le_maxDegree t
    _ ≤ _ := by
      rw [card_neighborFinset_eq_degree]; exact Nat.mul_le_mul_right _ (G.degree_le_maxDegree x)

private lemma improving_vertex (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {x y : V} (g : G.Adj x y) (h : H.Adj x y)
    (size : 2 * G.maxDegree * H.maxDegree < Fintype.card V) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ (∀ t, G.Adj x t → ¬ H.Adj t z) ∧ (∀ t, H.Adj x t → ¬ G.Adj t z) := by
  classical
  let S := links G H x
  let T := links H G x
  have hs : x ∈ S := mem_links.mpr ⟨y, g, h.symm⟩
  have ht : x ∈ T := mem_links.mpr ⟨y, h, g.symm⟩
  -- The conflict x--y gives a return to x in both orders. Count x only once.
  have inter : 0 < (S ∩ T).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hs, ht⟩⟩
  have eq := card_union_add_card_inter S T
  have a : S.card ≤ G.maxDegree * H.maxDegree := card_links ..
  have b : T.card ≤ G.maxDegree * H.maxDegree := by simpa only [mul_comm] using card_links H G x
  have c := card_insert_le y (S ∪ T)
  rw [Nat.mul_assoc] at size
  have lt : (insert y (S ∪ T)).card < (univ : Finset V).card := by rw [card_univ]; omega
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card lt
  simp only [mem_insert, mem_union, not_or] at hz
  exact ⟨z, fun e => hz.2.1 (e ▸ hs), hz.1, fun t hx he => hz.2.1 (mem_links.mpr ⟨t, hx, he⟩),
    fun t hx he => hz.2.2 (mem_links.mpr ⟨t, hx, he⟩)⟩

omit [Fintype V] in
private lemma swap_conflict {G H : SimpleGraph V} [DecidableEq V] {x z : V}
    (gh : ∀ t, G.Adj x t → ¬ H.Adj t z) (hg : ∀ t, H.Adj x t → ¬ G.Adj t z)
    {a b : V} (gab : G.Adj a b) (hab : H.Adj (Equiv.swap x z a) (Equiv.swap x z b)) :
    H.Adj a b := by
  simp only [Equiv.swap_apply_def] at hab
  split_ifs at hab <;> grind [SimpleGraph.adj_comm, SimpleGraph.irrefl]

/-- **Sauer–Spencer packing theorem.** Let $G$ and $H$ be simple graphs on two sets of $n$
vertices, with maximum degrees $d$ and $e$. If $2de<n$, there is a bijection between their
vertex sets taking every edge of $G$ to a nonedge of $H$.

Source: N. Sauer and J. Spencer, as stated in H. Kaul and A. Kostochka, *Extremal Graphs for a
Graph Packing Theorem of Sauer and Spencer*,
[Theorem 1.1, p. 409](https://kostochk.web.illinois.edu/docs/2008/cpc07k.pdf#page=1). -/
public theorem sauerSpencer_packing (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (order : Fintype.card V = Fintype.card W)
    (size : 2 * G.maxDegree * H.maxDegree < Fintype.card V) :
    ∃ e : V ≃ W, ∀ ⦃a b⦄, G.Adj a b → ¬ H.Adj (e a) (e b) := by
  classical
  let bad (e : V ≃ W) : Finset (V × V) :=
    univ.filter fun p => G.Adj p.1 p.2 ∧ H.Adj (e p.1) (e p.2)
  have init := Fintype.equivOfCardEq order
  obtain ⟨e, _, best⟩ := exists_min_image (univ : Finset (V ≃ W)) (fun e => (bad e).card)
    ⟨init, mem_univ _⟩
  refine ⟨e, fun {x y} g h => ?_⟩
  let B := H.comap e
  have bound : B.maxDegree ≤ H.maxDegree := (Iso.comap e H).toCopy.maxDegree_mono
  obtain ⟨z, _, zy, gh, hg⟩ := improving_vertex G B g h
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ bound) size)
  let f := (Equiv.swap x z).trans e
  -- Swapping x and z creates no conflicts, and the old conflict (x,y) disappears.
  have sub : bad f ⊆ bad e := by
    rintro ⟨a, b⟩ hp; simp only [bad, mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, swap_conflict (H := B) gh hg hp.1 hp.2⟩
  have strict : bad f ⊂ bad e := (ssubset_iff_of_subset sub).mpr ⟨(x, y),
    mem_filter.mpr ⟨mem_univ _, g, h⟩, by
      intro hp
      have hb : B.Adj (Equiv.swap x z x) (Equiv.swap x z y) := (mem_filter.mp hp).2.2
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne g.ne.symm zy.symm] at hb
      exact gh y g hb.symm⟩
  exact (not_lt_of_ge (best f (mem_univ _))) (card_lt_card strict)

open Classical in
/-- **A prescribed spanning regular subgraph in a dense host.** Let $F$ be $r$-regular and
$D$ have minimum degree $d$, both on $n$ vertices. If $2r(n-1-d)<n$, then $D$ has a spanning
$r$-regular subgraph isomorphic to $F$.

Source: N. Sauer and J. Spencer's packing theorem as stated in H. Kaul and A. Kostochka,
*Extremal Graphs for a Graph Packing Theorem of Sauer and Spencer*,
[Theorem 1.1, p. 409](https://kostochk.web.illinois.edu/docs/2008/cpc07k.pdf#page=1).
The conclusion for a prescribed regular graph is derived here by taking the host complement. -/
public theorem IsRegularOfDegree.exists_spanning_iso_of_dense_host {F : SimpleGraph V} {r : ℕ}
    [F.LocallyFinite] (reg : F.IsRegularOfDegree r) (D : SimpleGraph W) [DecidableRel D.Adj]
    (order : Fintype.card V = Fintype.card W)
    (dense : 2 * r * (Fintype.card W - 1 - D.minDegree) < Fintype.card W) :
    ∃ S : D.Subgraph, S.IsSpanning ∧ (∀ w, S.degree w = r) ∧ Nonempty (F ≃g S.coe) := by
  classical
  have deg : Dᶜ.maxDegree ≤ Fintype.card W - 1 - D.minDegree := by
    apply maxDegree_le_of_forall_degree_le; intro w
    rw [degree_compl]; exact Nat.sub_le_sub_left (D.minDegree_le_degree w) _
  have fdeg : F.maxDegree ≤ r := by
    apply maxDegree_le_of_forall_degree_le; intro a
    rw [← ncard_neighborSet]; exact (ncard_neighborSet F a).le.trans (reg a).le
  obtain ⟨e, he⟩ := sauerSpencer_packing F Dᶜ order (by
    rw [order]; exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 2 fdeg) deg) dense)
  let K := F.map e.toEmbedding
  have sub : K ≤ D := by
    intro u v; obtain ⟨a, rfl⟩ := e.surjective u; obtain ⟨b, rfl⟩ := e.surjective v
    intro adj; have edge := (map_adj_apply (f := e.toEmbedding)).mp adj
    by_contra hn; exact he edge (⟨e.injective.ne edge.ne, hn⟩ : Dᶜ.Adj (e a) (e b))
  refine ⟨toSubgraph K sub, toSubgraph.isSpanning K sub, ?_, ?_⟩
  · intro w; obtain ⟨a, rfl⟩ := e.surjective w
    rw [degree_toSubgraph]; exact (F.degree_map_apply e.toEmbedding a).trans (reg a)
  · exact ⟨(Iso.map e F).trans (Subgraph.topIso (G := K)).symm⟩

omit [Fintype V] in
/-- **Clique obstruction to packing a perfect matching.** If $F$ is $1$-regular and $H$ has
a clique containing more than half of its vertices, no bijection can take every edge of $F$
to a nonedge of $H$.

Source: H. Kaul and A. Kostochka, *Extremal Graphs for a Graph Packing Theorem of Sauer and
Spencer*, [sharpness example after Theorem 1.1, p. 409](https://kostochk.web.illinois.edu/docs/2008/cpc07k.pdf#page=1),
for a perfect matching and a clique of size $n/2+1$. -/
public theorem IsRegularOfDegree.not_packing_of_large_clique {F : SimpleGraph V}
    [F.LocallyFinite] (reg : F.IsRegularOfDegree 1) {H : SimpleGraph W} {S : Finset W}
    (cl : H.IsClique (S : Set W)) (large : Fintype.card W < 2 * S.card) :
    ¬ ∃ e : V ≃ W, ∀ ⦃a b⦄, F.Adj a b → ¬ H.Adj (e a) (e b) := by
  classical
  rintro ⟨e, he⟩
  have uniq (a : V) := degree_eq_one_iff_existsUnique_adj.mp (reg a)
  let mate (a : V) := (uniq a).choose
  have edge (a) : F.Adj a (mate a) := (uniq a).choose_spec.1
  have inj : Function.Injective mate := by
    intro a b eq
    have m := uniq (mate a)
    exact m.unique (edge a).symm (by rw [eq]; exact (edge b).symm)
  let f (x : S) := e (mate (e.symm x))
  have out (x : S) : f x ∉ S := by
    intro inside
    have h := he (edge (e.symm x))
    rw [e.apply_symm_apply] at h
    exact h (cl x.2 inside (by simpa [f] using e.injective.ne (edge (e.symm x)).ne))
  have le := Fintype.card_le_of_injective (fun x : S => (⟨f x, out x⟩ : {y : W // y ∉ S}))
    (fun x y eq => Subtype.ext (e.symm.injective (inj (e.injective (congrArg Subtype.val eq)))))
  simp only [Fintype.card_subtype_compl, Fintype.card_coe] at le
  have := S.card_le_univ; omega

end SimpleGraph
