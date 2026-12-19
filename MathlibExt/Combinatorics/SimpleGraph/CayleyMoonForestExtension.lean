/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring

/-!
# The Cayley–Moon forest extension formula

Count trees on the original vertices containing every prescribed forest edge. Joining
two components merges their vertex sets; the `|A||B|` different choices of endpoints
are distinct edges even though they have the same effect on the partition. We count
extensions with a marked added edge in two ways.
-/
namespace SimpleGraph.CayleyMoon
open Finset Function
variable {V : Type*}

/-- **Trees extending a prescribed spanning forest.** The lower condition means
literal inclusion of simple graph edges on the same vertex type. Isolated vertices
of the prescribed forest remain vertices that must be spanned.

Source: Cameron and Kagan, [*Counting spanning trees containing a forest: a short proof*, Thm. 1, pp. 1–2](https://arxiv.org/pdf/2210.09009v1#page=1). -/
public abbrev Extension (F : SimpleGraph V) := {T : SimpleGraph V // F ≤ T ∧ T.IsTree}

/-- **Natural cardinality of spanning tree extensions.** On a finite label set this counts
unrooted trees containing the prescribed edges, without ordering the added edges. On an
infinite label set `Nat.card` returns zero if the extension type is infinite; a zero value
alone then does not imply that no extension exists.

Source: Cameron–Kagan, [Thm. 1, p. 1](https://arxiv.org/pdf/2210.09009v1#page=1). -/
@[expose] public noncomputable def count (F : SimpleGraph V) := Nat.card (Extension F)

section Blocks
variable [Finite V]
/-- **The component containing a given label.** Its elements are precisely the
vertices reachable by prescribed edges, including the label itself.

Source: Cameron–Kagan, [contraction of forest components, p. 2](https://arxiv.org/pdf/2210.09009v1#page=2). -/
public noncomputable def bag (F : SimpleGraph V) (x : V) := (Set.toFinite
    {v | F.Reachable x v}).toFinset
private lemma mem_bag {F : SimpleGraph V} {x y : V} : y ∈ bag F x ↔ F.Reachable x y := by simp [bag]
private lemma inside (F : SimpleGraph V) (x : V) : x ∈ bag F x := mem_bag.mpr (.refl _)
private lemma same {F : SimpleGraph V} {x y : V} : bag F x = bag F y ↔ F.Reachable x y := by
  constructor
  · intro eq; exact mem_bag.mp (eq ▸ inside F y)
  · intro p; ext z; rw [mem_bag, mem_bag]; exact ⟨fun q => p.symm.trans q, fun q => p.trans q⟩

/-- **Partition into actual connected components.** Repetitions of equal vertex
sets are removed; a component of size one contributes a singleton, not an empty set.

Source: Cameron–Kagan, [Thm. 1 and its proof, pp. 1–2](https://arxiv.org/pdf/2210.09009v1#page=1). -/
public noncomputable def blocks (F : SimpleGraph V) := (Set.toFinite (Set.range (bag F))).toFinset
private lemma has {F : SimpleGraph V} {A : Finset V} : A ∈ blocks F ↔ ∃ x, bag F x = A := by
  simp [blocks]
private lemma block (F : SimpleGraph V) (x : V) : bag F x ∈ blocks F := has.mpr ⟨x, rfl⟩
private lemma bag_eq {F : SimpleGraph V} {A : Finset V} (am : A ∈ blocks F) {x : V} (xm :
    x ∈ A) : bag F x = A := by
  obtain ⟨y, rfl⟩ := has.mp am; exact same.mpr (mem_bag.mp xm).symm
private lemma disjoint_blocks {F : SimpleGraph V} {A B : Finset V} (am : A ∈ blocks F) (bm :
    B ∈ blocks F) (ne : A ≠ B) : Disjoint A B := by
  apply Finset.disjoint_left.mpr; intro v a b; exact ne ((bag_eq am a).symm.trans (bag_eq bm b))
private lemma block_nonempty {F : SimpleGraph V} {A : Finset V} (am : A ∈ blocks F) :
    A.Nonempty := by
  obtain ⟨x, rfl⟩ := has.mp am; exact ⟨x, inside F x⟩
private noncomputable def supportBag {F : SimpleGraph V} (c : F.ConnectedComponent) :=
    (Set.toFinite c.supp).toFinset
private lemma support_bag (F : SimpleGraph V) (x : V) : supportBag
    (F.connectedComponentMk x) = bag F x := by
  ext y; simp [supportBag, bag, ConnectedComponent.eq, reachable_comm]
private lemma support_inj (F : SimpleGraph V) : Injective (supportBag (F := F)) := by
  intro c d e
  obtain ⟨x, rfl⟩ := c.exists_rep
  obtain ⟨y, rfl⟩ := d.exists_rep
  exact ConnectedComponent.sound (same.mp ((support_bag F x).symm.trans (e.trans
    (support_bag F y))))
private lemma support_image [DecidableEq V] (F : SimpleGraph V) [Fintype F.ConnectedComponent] :
    univ.image (supportBag (F := F)) = blocks F := by
  ext A; rw [has]; constructor
  · intro m
    obtain ⟨c, _, rfl⟩ := mem_image.mp m
    obtain ⟨x, rfl⟩ := c.exists_rep; exact ⟨x, (support_bag F x).symm⟩
  · rintro ⟨x, rfl⟩; exact mem_image.mpr ⟨_, mem_univ _, support_bag F x⟩
/-- **Number of component blocks.** The partition tracks every Mathlib connected
component exactly once, including singleton components.

Source: Cameron–Kagan, [Thm. 1, p. 1](https://arxiv.org/pdf/2210.09009v1#page=1). -/
public theorem card_blocks (F : SimpleGraph V) : (blocks F).card = Nat.card F.ConnectedComponent :=
    by
  classical
  let _ := Fintype.ofFinite V
  rw [← support_image, card_image_of_injective _ (support_inj F), card_univ,
    Nat.card_eq_fintype_card]
private lemma total_size (F : SimpleGraph V) : ∑ A ∈ blocks F, A.card = Nat.card V := by
  classical
  let _ := Fintype.ofFinite V
  have eq : (blocks F).biUnion id = univ := eq_univ_of_forall (fun v => mem_biUnion.mpr ⟨bag F v,
    block F v, inside F v⟩)
  rw [← Fintype.card_eq_nat_card, ← card_univ, ← eq]
  symm; apply card_biUnion; intro A am B bm ne; exact disjoint_blocks am bm ne
omit [Finite V] in
private lemma carry {F H : SimpleGraph V} (le : F ≤ H) {a b : V} (p : F.Reachable a b) :
    H.Reachable a b := p.mono le
omit [Finite V] in
private lemma stay {H : SimpleGraph V} (S : Finset V) (cl : ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S)
    {a b : V} (p : H.Reachable a b) (am : a ∈ S) : b ∈ S := by
  obtain ⟨w⟩ := p; induction w with | nil => exact am | cons e _ ih => exact ih (cl _ am _ e)
private lemma adj_stay {F : SimpleGraph V} {A : Finset V} (am : A ∈ blocks F) {x y : V} (xm :
    x ∈ A) (e : F.Adj x y) : y ∈ A := by
  rw [← bag_eq am xm]; exact mem_bag.mpr e.reachable

omit [Finite V] in
private lemma added_le {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : edge x y ≤ G := by
  intro a b e; rcases ((edge_adj ..).mp e).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.symm
private lemma merge_bag [DecidableEq V] (F : SimpleGraph V) {A B : Finset V} (am :
    A ∈ blocks F) (bm : B ∈ blocks F) (ne : A ≠ B) {x y : V} (xm : x ∈ A) (ym : y ∈ B)
      (v : V) : bag (F ⊔ edge x y) v = if v ∈ A ∪ B then A ∪ B else bag F v := by
  classical
  let H := F ⊔ edge x y; have dj := disjoint_blocks am bm ne
  have xy : x ≠ y := fun h => Finset.disjoint_left.mp dj xm (h ▸ ym)
  have step : H.Reachable x y := (show H.Adj x y from
    Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, xy⟩)).reachable
  have xa {a : V} (m : a ∈ A) : H.Reachable x a := carry (F :=
    F) le_sup_left (mem_bag.mp (bag_eq am xm ▸ m))
  have yb {b : V} (m : b ∈ B) : H.Reachable y b := carry (F :=
    F) le_sup_left (mem_bag.mp (bag_eq bm ym ▸ m))
  have all {w : V} (m : w ∈ A ∪ B) : H.Reachable x w :=
    (mem_union.mp m).elim xa (fun b => step.trans (yb b))
  split
  · rename_i m; ext w; rw [mem_bag]; constructor
    · intro p; apply stay (A ∪ B) _ p m; intro u um z e; rcases e with e | e
      · exact (mem_union.mp um).elim (fun a => mem_union_left _ (adj_stay am a e))
          (fun b => mem_union_right _ (adj_stay bm b e))
      · rcases ((edge_adj ..).mp e).1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact mem_union_right _ ym
        · exact mem_union_left _ xm
    · exact fun wm => (all m).symm.trans (all wm)
  · rename_i out; ext w; rw [mem_bag]; constructor
    · intro p; apply stay (bag F v) _ p (inside F v); intro u um z e; rcases e with e | e
      · exact adj_stay (block F v) um e
      · have na : u ≠ x := fun h => out (mem_union_left B (bag_eq am xm ▸ mem_bag.mpr (mem_bag.mp
          (h ▸ um)).symm))
        have nb : u ≠ y := fun h => out (mem_union_right A (bag_eq bm ym ▸ mem_bag.mpr (mem_bag.mp
          (h ▸ um)).symm))
        exact (((edge_adj ..).mp e).1.elim (fun h => na h.1) (fun h => nb h.1)).elim
    · exact fun wm => carry (F := F) le_sup_left (mem_bag.mp wm)

/-- **One connecting edge merges exactly two components.** Their vertex sets
are replaced by their union; all other component sets are unchanged. The result
depends on the endpoint components but not on the particular endpoint labels.

Source: Cameron–Kagan, [Thm. 1, contraction argument, p. 2](https://arxiv.org/pdf/2210.09009v1#page=2). -/
public theorem merge_blocks [DecidableEq V] (F : SimpleGraph V) {A B : Finset V} (am :
    A ∈ blocks F) (bm : B ∈ blocks F) (ne : A ≠ B) {x y : V} (xm : x ∈ A) (ym : y ∈ B) : blocks
      (F ⊔ edge x y) = insert (A ∪ B) (((blocks F).erase A).erase B) := by
  classical
  ext C; rw [has]; constructor
  · rintro ⟨v, rfl⟩; rw [merge_bag F am bm ne xm ym]; split
    · exact mem_insert_self ..
    · rename_i out
      have av : bag F v ≠ A := fun eq => out (mem_union_left _ (eq ▸ inside F v))
      have bv : bag F v ≠ B := fun eq => out (mem_union_right _ (eq ▸ inside F v))
      exact mem_insert_of_mem (mem_erase.mpr ⟨bv, mem_erase.mpr ⟨av, block F v⟩⟩)
  · intro m; rcases mem_insert.mp m with rfl | m
    · exact ⟨x, by rw [merge_bag F am bm ne xm ym]; simp [xm]⟩
    · obtain ⟨nb, m'⟩ := mem_erase.mp m
      obtain ⟨na, old⟩ := mem_erase.mp m'; obtain ⟨v, rfl⟩ := has.mp old
      refine ⟨v, ?_⟩
      rw [merge_bag F am bm ne xm ym]
      apply ite_eq_right_iff.mpr
      intro uv
      exfalso; exact (mem_union.mp uv).elim (fun h => na (bag_eq am h)) (fun h => nb (bag_eq bm h))
end Blocks

section Counting
variable [Fintype V] [DecidableEq V]
private noncomputable def trees (F : SimpleGraph V) : Finset (SimpleGraph V) := by
  classical exact univ.filter (fun T => F ≤ T ∧ T.IsTree)
private lemma mem_trees {F T : SimpleGraph V} : T ∈ trees F ↔ F ≤ T ∧ T.IsTree := by
  classical simp [trees]
private lemma card_trees (F : SimpleGraph V) : (trees F).card = count F := by
  classical
  change _ = Nat.card {T : SimpleGraph V // F ≤ T ∧ T.IsTree}
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
end Counting

private noncomputable def arcs [Finite V] (F : SimpleGraph V) := (Set.toFinite {p :
    V × V | F.Adj p.1 p.2}).toFinset
private lemma in_arcs [Finite V] {F : SimpleGraph V} {p : V × V} : p ∈ arcs F ↔ F.Adj p.1 p.2 := by
  classical simp [arcs]
private lemma arc_size [Finite V] (F : SimpleGraph V) : (arcs F).card = 2 * F.edgeSet.ncard := by
  classical
  let _ := Fintype.ofFinite V
  let d : ↥(arcs F) ≃ F.Dart := {toFun := fun p => ⟨p.val, in_arcs.mp p.prop⟩, invFun :=
    fun e => ⟨e.toProd, in_arcs.mpr e.adj⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl}
  have eq := (Fintype.card_congr d).trans F.dart_card_eq_twice_card_edges
  simpa [Set.ncard_eq_toFinset_card', edgeFinset] using eq

section CountingMore
variable [Fintype V] [DecidableEq V]

/-- **Oriented choices for the next connecting edge.** Each unordered edge
between different prescribed components occurs twice, once in each direction.
Internal missing edges are excluded because adding one would form a cycle.

Source: Cameron–Kagan, [Thm. 1, pp. 1–2](https://arxiv.org/pdf/2210.09009v1#page=2); the oriented double count is derived here. -/
public noncomputable def cross (F : SimpleGraph V) : Finset (V × V) := by
  classical exact univ.filter (fun p => bag F p.1 ≠ bag F p.2)
private lemma in_cross {F : SimpleGraph V} {p : V × V} : p ∈ cross F ↔ bag F p.1 ≠ bag F p.2 := by
  classical simp [cross]
private lemma row {F T : SimpleGraph V} (ok : T ∈ trees F) : ((cross F).filter
    (fun p => p ∈ arcs T)).card = 2 * ((blocks F).card - 1) := by
  classical
  obtain ⟨ft, tree⟩ := mem_trees.mp ok
  have eq : (cross F).filter (fun p => p ∈ arcs T) = arcs T \ arcs F := by
    ext p; rw [mem_filter, in_cross, mem_sdiff, in_arcs, in_arcs]; constructor
    · rintro ⟨ne, adj⟩; exact ⟨adj, fun fa => ne (same.mpr fa.reachable)⟩
    · rintro ⟨adj, no⟩; refine ⟨?_, adj⟩; intro id
      have ac := tree.isAcyclic.anti (sup_le ft (added_le adj))
      exact (((isAcyclic_sup_fromEdgeSet_iff.mp ac).2 (same.mp id)).elim adj.ne no)
  have sub : arcs F ⊆ arcs T := fun p m => in_arcs.mpr (ft (in_arcs.mp m))
  rw [eq, card_sdiff_of_subset sub, arc_size, arc_size, card_blocks]
  have a := (tree.isAcyclic.anti ft).ncard_edgeSet_add_card_connectedComponent
  have b := tree.ncard_edgeSet_add_one; omega
private lemma column (F : SimpleGraph V) {p : V × V} (m : p ∈ cross F) : ((trees F).filter
    (fun T => p ∈ arcs T)) = trees (F ⊔ edge p.1 p.2) := by
  classical
  have ne : p.1 ≠ p.2 := fun e => (in_cross.mp m) (congrArg (bag F) e)
  ext T; rw [mem_filter, mem_trees, mem_trees, in_arcs]; constructor
  · rintro ⟨⟨ft, tree⟩, adj⟩; exact ⟨sup_le ft (added_le adj), tree⟩
  · rintro ⟨le, tr⟩
    exact ⟨⟨le_sup_left.trans le, tr⟩, le (Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, ne⟩))⟩

/-- **Marked-new-edge recurrence.** Summing the extension counts after adding
each possible oriented intercomponent edge counts every completing tree exactly
twice its number of new edges. The factor of two is only the direction of the
mark; the extension count itself is undirected.

Source: Cameron–Kagan, [Thm. 1, pp. 1–2](https://arxiv.org/pdf/2210.09009v1#page=1); marked-edge recurrence derived here. -/
public theorem marked_edge (F : SimpleGraph V) : count F * (2 *
    ((blocks F).card - 1)) = ∑ p ∈ cross F, count (F ⊔ edge p.1 p.2) := by
  classical
  let R (T : SimpleGraph V) (p : V × V) := p ∈ arcs T
  have eq := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := trees F) (t :=
    cross F) R
  change (∑ T ∈ trees F, ((cross F).filter (fun p => p ∈ arcs T)).card) =
    ∑ p ∈ cross F, ((trees F).filter (fun T => p ∈ arcs T)).card at eq
  rw [Finset.sum_const_nat (fun T m => row m), card_trees] at eq
  exact eq.trans (sum_congr rfl (fun p pm => (congrArg card (column F pm)).trans (card_trees _)))
private lemma cross_sum (F : SimpleGraph V) (w : Finset V → Finset V → ℕ) :
    ∑ p ∈ cross F, w (bag F p.1) (bag F p.2) = ∑ A ∈ blocks F, ∑ B ∈ (blocks F).erase A,
      A.card * B.card * w A B := by
  classical
  let P := blocks F
  -- Group ordered label pairs by their two distinct endpoint blocks.
  let f (A : Finset V) := ((P.erase A).biUnion (fun B => A ×ˢ B))
  have union : P.biUnion f = cross F := by
    ext ⟨x, y⟩; rw [mem_biUnion, in_cross]; constructor
    · rintro ⟨A, am, m⟩
      obtain ⟨B, bm, xy⟩ := mem_biUnion.mp m
      obtain ⟨ne, bp⟩ := mem_erase.mp bm; obtain ⟨xa, yb⟩ := mem_product.mp xy
      rw [bag_eq am xa, bag_eq bp yb]; exact ne.symm
    · intro ne
      exact ⟨bag F x, block F x, mem_biUnion.mpr ⟨bag F y, mem_erase.mpr ⟨ne.symm, block F y⟩,
        mem_product.mpr ⟨inside F x, inside F y⟩⟩⟩
  have dis : (↑P : Set (Finset V)).PairwiseDisjoint f := by
    intro A am B bm ne
    apply Finset.disjoint_left.mpr
    rintro ⟨x, y⟩ xm ym
    obtain ⟨_, _, a⟩ := mem_biUnion.mp xm
    obtain ⟨_, _, b⟩ := mem_biUnion.mp ym
    exact ne ((bag_eq am (mem_product.mp a).1).symm.trans (bag_eq bm (mem_product.mp b).1))
  rw [← union, Finset.sum_biUnion dis]; apply sum_congr rfl; intro A am
  unfold f; rw [Finset.sum_biUnion]
  · apply sum_congr rfl; intro B bm
    rw [← card_product]
    apply sum_const_nat
    intro p pm
    obtain ⟨xa, yb⟩ := mem_product.mp pm; rw [bag_eq am xa, bag_eq (mem_erase.mp bm).2 yb]
  · intro B bm C cm ne
    apply Finset.disjoint_left.mpr
    intro p pb pc
    exact ne ((bag_eq (mem_erase.mp bm).2 (mem_product.mp pb).2).symm.trans (bag_eq
      (mem_erase.mp cm).2 (mem_product.mp pc).2))
end CountingMore

private lemma rest_prod [DecidableEq V] (P : Finset (Finset V)) {A B : Finset V} (am : A ∈ P)
    (bm : B ∈ P) (ne : A ≠ B) :
    (∏ C ∈ (P.erase A).erase B, C.card) * B.card * A.card = ∏ C ∈ P, C.card := by
  rw [prod_erase_mul _ _ (mem_erase.mpr ⟨ne.symm, bm⟩), prod_erase_mul _ _ am]
private lemma merge_new [Finite V] [DecidableEq V] (F : SimpleGraph V) {A B : Finset V} (am :
    A ∈ blocks F) (bm : B ∈ blocks F) (ne : A ≠ B) : A ∪ B ∉ blocks F := by
  intro m; obtain ⟨x, xa⟩ := block_nonempty am; obtain ⟨y, yb⟩ := block_nonempty bm
  exact ne ((bag_eq am xa).symm.trans ((bag_eq m (mem_union_left B xa)).trans ((bag_eq m
    (mem_union_right A yb)).symm.trans (bag_eq bm yb))))
private lemma merge_stats [Finite V] [DecidableEq V] (F : SimpleGraph V) {A B : Finset V} (am :
    A ∈ blocks F) (bm : B ∈ blocks F) (ne : A ≠ B) {x y : V} (xm : x ∈ A) (ym : y ∈ B) :
    let Q := blocks (F ⊔ edge x y)
    Q.card + 1 = (blocks F).card ∧ (∏ C ∈ Q, C.card) =
      (A.card + B.card) * (∏ C ∈ ((blocks F).erase A).erase B, C.card) := by
  have fresh : A ∪ B ∉ ((blocks F).erase A).erase B :=
    fun m => merge_new F am bm ne (mem_of_mem_erase (mem_of_mem_erase m))
  dsimp only
  rw [merge_blocks F am bm ne xm ym]
  simp only [card_insert_of_notMem fresh, prod_insert fresh, card_union_of_disjoint
    (disjoint_blocks am bm ne)]
  have h := card_erase_add_one am
  have bm' : B ∈ (blocks F).erase A := mem_erase.mpr ⟨ne.symm, bm⟩
  have z := card_erase_add_one bm'; exact ⟨(congrArg (·+1) z).trans h, trivial⟩
private lemma erase_sum [DecidableEq V] (P : Finset (Finset V)) :
    (∑ A ∈ P, ∑ B ∈ P.erase A, (A.card + B.card)) = 2 * ((P.card - 1) * (∑ A ∈ P, A.card)) := by
  classical
  have inner (A : Finset V) (am : A ∈ P) : ∑ B ∈ P.erase A, (A.card + B.card) =
    (P.card - 1) * A.card + ((∑ B ∈ P, B.card) - A.card) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_erase_of_mem am]
    have eq := sum_erase_add P Finset.card am; congr 1; omega
  rw [sum_congr rfl inner, sum_add_distrib, ← mul_sum]
  have eq (A : Finset V) (am : A ∈ P) : ((∑ B ∈ P, B.card) - A.card) + A.card = ∑ B ∈ P, B.card :=
    Nat.sub_add_cancel (single_le_sum (fun _ _ => Nat.zero_le _) am)
  have z := sum_congr rfl eq; rw [sum_add_distrib, sum_const, nsmul_eq_mul] at z
  cases n : P.card with
  | zero => have e := card_eq_zero.mp n; subst P; simp
  | succ j =>
    rw [n] at z; simp only [Nat.add_one_sub_one]
    change _ + _ = (j + 1) * (∑ A ∈ P, A.card) at z
    rw [Nat.add_mul, one_mul] at z; omega

/-- **A prescribed tree has exactly one extension.** A connected spanning tree
contained in another tree is the whole tree, so the one-component case is not an
instance of a natural exponent truncated from minus one.

Source: Cameron–Kagan, [Thm. 1, p. 1](https://arxiv.org/pdf/2210.09009v1#page=1), one-component boundary case. -/
public theorem count_tree [Finite V] {F : SimpleGraph V} (tree : F.IsTree) : count F = 1 := by
  classical
  let _ := Fintype.ofFinite V
  have eq : trees F = {F} := by
    ext T; rw [mem_trees, mem_singleton]; constructor
    · rintro ⟨ft, tr⟩
      exact le_antisymm ((isTree_iff_minimal_connected.mp tr).2 tree.connected ft) ft
    · rintro rfl; exact ⟨le_rfl, tree⟩
  rw [← card_trees, eq, card_singleton]
private lemma nonempty_blocks [Finite V] [Nonempty V] (F : SimpleGraph V) : 0 < (blocks F).card :=
    card_pos.mpr ⟨_, block F (Classical.arbitrary V)⟩
private lemma scaled [Finite V] [Nonempty V] (F : SimpleGraph V) (forest : F.IsAcyclic) :
    count F * (Nat.card V) ^ 2 = (Nat.card V) ^ (blocks F).card * (∏ A ∈ blocks F, A.card) := by
  classical
  let _ := Fintype.ofFinite V
  let n := Nat.card V
  have go (c : ℕ) (F : SimpleGraph V) (forest : F.IsAcyclic) (size : (blocks F).card =
    c) : count F * n ^ 2 = n ^ c * (∏ A ∈ blocks F, A.card) := by
    induction c using Nat.strong_induction_on generalizing F with
    | ind c ih =>
      have positive := nonempty_blocks F
      cases c with
      | zero => omega
      | succ c =>
        cases c with
        | zero =>
          have conn : F.Connected := card_connectedComponent_eq_one_iff.mp
            ((card_blocks F).symm.trans size)
          have tree : F.IsTree := ⟨conn, forest⟩; obtain ⟨A, eq⟩ := card_eq_one.mp size
          have sum := total_size F
          rw [eq, sum_singleton] at sum
          rw [count_tree tree, eq, prod_singleton, sum]; simp [n, pow_two]
        | succ j =>
          let P := blocks F; let prod := ∏ A ∈ P, A.card
          let w (A B : Finset V) := n ^ (j + 1) * ((A.card + B.card) * (∏ C ∈ (P.erase A).erase B,
            C.card))
          have term (p : V × V) (pm : p ∈ cross F) : count (F ⊔ edge p.1 p.2) * n ^ 2 =
            w (bag F p.1) (bag F p.2) := by
            have ne := in_cross.mp pm
            have stats := merge_stats F (block F _) (block F _) ne (inside F p.1) (inside F p.2)
            have sz := stats.1; change (blocks (F ⊔ edge p.1 p.2)).card + 1 = P.card at sz
            change P.card = j + 1 + 1 at size
            have smaller : (blocks (F ⊔ edge p.1 p.2)).card = j + 1 := by omega
            have ind := ih (j + 1) (Nat.lt_succ_self _) _
              (forest.sup_edge_of_not_reachable (mt same.mpr ne)) smaller
            exact ind.trans (congrArg (n ^ (j + 1) * ·) stats.2)
          -- The endpoint multiplicity cancels the two missing factors in
          -- the product over blocks untouched by the contraction.
          have group (A : Finset V) (am : A ∈ P) (B : Finset V)
            (bm : B ∈ P.erase A) : A.card * B.card * w A B =
              (n ^ (j + 1) * prod) * (A.card + B.card) := by
            obtain ⟨ne, mem⟩ := mem_erase.mp bm
            change _ = (_ * (∏ C ∈ P, C.card)) * _
            rw [← rest_prod P am mem ne.symm]; dsimp [w]; ring
          have sum : ∑ A ∈ P, ∑ B ∈ P.erase A, A.card * B.card * w A B =
            (n ^ (j + 1) * prod) * (2 * ((P.card - 1) * n)) := by
            calc
              _ = ∑ A ∈ P, ∑ B ∈ P.erase A, (n ^ (j + 1) * prod) * (A.card + B.card) :=
                sum_congr rfl (fun A am => sum_congr rfl (group A am))
              _ = (n ^ (j + 1) * prod) * (∑ A ∈ P, ∑ B ∈ P.erase A, (A.card + B.card)) := by
                simp only [mul_sum]
              _ = _ := by rw [erase_sum, total_size]
          have recurrence := congrArg (· * n ^ 2) (marked_edge F)
          simp only [sum_mul] at recurrence
          rw [sum_congr rfl term, cross_sum F w, sum] at recurrence
          have positiveFactor : 0 < 2 * (P.card - 1) := by change P.card = j + 1 + 1 at size; omega
          apply Nat.eq_of_mul_eq_mul_left positiveFactor
          calc
            (2 * (P.card - 1)) * (count F * n ^ 2) = count F * (2 * (P.card - 1)) * n ^ 2 := by ring
            _ = _ := recurrence
            _ = (2 * (P.card - 1)) * (n ^ (j + 1 + 1) * prod) := by rw [pow_succ n (j + 1)]; ring
  exact go _ F forest rfl

/-- **Cayley–Moon forest-extension formula.** Let `F` be a fixed labeled
spanning forest with `c ≥ 2` components on `n` vertices. The number of labeled
trees in the complete graph that contain every edge of `F` is `n^(c−2)` times
the product of the component orders. A connected forest has one completion instead.

Source: J. W. Moon, *Counting Labelled Trees* (not read; unverified); Cameron–Kagan, [Thm. 1, pp. 1–2](https://arxiv.org/pdf/2210.09009v1#page=1). -/
public theorem moon [Finite V] (F : SimpleGraph V) (forest : F.IsAcyclic)
    (two : 2 ≤ (blocks F).card) :
    count F = (Nat.card V) ^ ((blocks F).card - 2) * (∏ A ∈ blocks F, A.card) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨A, am⟩ := card_pos.mp (show 0 < (blocks F).card by omega)
  obtain ⟨a, _⟩ := block_nonempty am; let _ : Nonempty V := ⟨a⟩
  have pos : 0 < (Nat.card V) ^ 2 := pow_pos Nat.card_pos _
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [scaled F forest]
  have eq : (Nat.card V) ^ ((blocks F).card) = (Nat.card V) ^ ((blocks F).card - 2) *
    (Nat.card V) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel two]
  rw [eq]; ring

/-- **Scaled identity including the connected forest.** Multiplying by `n²`
uniformly removes the exceptional negative exponent at one component; the empty
vertex type is excluded. Sizes are the actual supports of Mathlib components.

Source: Cameron–Kagan, [Thm. 1, p. 1](https://arxiv.org/pdf/2210.09009v1#page=1); denominator-free form derived here. -/
public theorem scaled_components [Finite V] [Nonempty V] (F : SimpleGraph V) (forest :
    F.IsAcyclic) : count F * (Nat.card V) ^ 2 = (Nat.card V) ^ (Nat.card F.ConnectedComponent) *
      (∏ A ∈ blocks F, A.card) := by
  classical
  let _ := Fintype.ofFinite V; rw [← card_blocks]; exact scaled F forest

section Contraction
variable {F : SimpleGraph V}
private abbrev π (F : SimpleGraph V) := F.connectedComponentMk
private lemma sameπ {a b : V} : π F a = π F b ↔ F.Reachable a b := ConnectedComponent.eq

/-- **Contract the prescribed components in an extending tree.** Retain precisely
the images of the new edges. The original forest edges are not available as extra
choices, and isolated original vertices are individual quotient vertices.

Source: Cameron–Kagan, [contraction in the proof of Thm. 1, p. 2](https://arxiv.org/pdf/2210.09009v1#page=2). -/
public noncomputable def quotientTree (F T : SimpleGraph V) : SimpleGraph F.ConnectedComponent :=
    fromEdgeSet (Sym2.map (π F) '' (T.edgeSet \ F.edgeSet))
private lemma cross_extra {T : SimpleGraph V} (ft : F ≤ T) (tree : T.IsTree) {x y : V} (ed :
    T.Adj x y) (out : ¬F.Adj x y) : π F x ≠ π F y := by
  intro eq
  have ac := tree.isAcyclic.anti (sup_le ft (added_le ed))
  exact ((isAcyclic_sup_fromEdgeSet_iff.mp ac).2 (sameπ.mp eq)).elim ed.ne out
private lemma lift_connected {T : SimpleGraph V} {Q : SimpleGraph F.ConnectedComponent} (ft :
    F ≤ T) (conn : Q.Connected) (bridge : ∀ {i j}, Q.Adj i j → ∃ x y, π F x = i ∧ π F y = j ∧
      T.Adj x y) : T.Connected := by
  classical
  obtain ⟨i⟩ := conn.nonempty; obtain ⟨w, _⟩ := i.exists_rep; let _ : Nonempty V := ⟨w⟩
  constructor; intro x y; obtain ⟨p⟩ := conn.preconnected (π F x) (π F y)
  have lift {i j : F.ConnectedComponent} (q : Q.Walk i j) (a b : V) (ai : π F a = i) (bj : π F b =
    j) : T.Reachable a b := by
    induction q generalizing a with
    | nil => exact carry ft (sameπ.mp (ai.trans bj.symm))
    | @cons i t j ed q ih =>
      obtain ⟨u, v, ui, vt, uv⟩ := bridge ed
      exact (carry ft (sameπ.mp (ai.trans ui.symm))).trans (uv.reachable.trans (ih v vt bj))
  exact lift p x y rfl rfl
-- Passing to the quotient can collapse a walk step, but preserves reachability.
private lemma projected_connected (F T : SimpleGraph V) (conn : T.Connected) :
    (quotientTree F T).Connected := by
  obtain ⟨x⟩ := conn.nonempty; let _ : Nonempty F.ConnectedComponent := ⟨π F x⟩
  constructor; intro i j; obtain ⟨u, rfl⟩ := i.exists_rep; obtain ⟨v, rfl⟩ := j.exists_rep
  obtain ⟨p⟩ := conn.preconnected u v; induction p with
  | nil => exact .refl _
  | @cons a b c e _ ih =>
    by_cases same : π F a = π F b
    · change (quotientTree F T).Reachable (π F a) (π F c); rw [same]; exact ih
    have no : ¬F.Adj a b := fun f => same (sameπ.mpr f.reachable)
    have adj : (quotientTree F T).Adj (π F a) (π F b) :=
      ⟨⟨s(a, b), ⟨T.mem_edgeSet.mpr e, mt F.mem_edgeSet.mp no⟩, rfl⟩, same⟩
    exact adj.reachable.trans ih
private lemma contracted_edges {T : SimpleGraph V} (ft : F ≤ T) (tree : T.IsTree) :
    (quotientTree F T).edgeSet = Sym2.map (π F) '' (T.edgeSet \ F.edgeSet) := by
  rw [quotientTree, edgeSet_fromEdgeSet]; apply Disjoint.sdiff_eq_left; apply Set.disjoint_left.mpr
  rintro _ ⟨e, m, rfl⟩ diag; revert m diag; induction e using Sym2.inductionOn with
  | _ x y =>
    intro m h
    exact cross_extra ft tree (T.mem_edgeSet.mp m.1) (mt F.mem_edgeSet.mpr m.2)
      (Sym2.mk_isDiag_iff.mp h)
private lemma extra_size [Finite V] {T : SimpleGraph V} (ft : F ≤ T) (tree : T.IsTree) :
    (T.edgeSet \ F.edgeSet).ncard + 1 = Nat.card F.ConnectedComponent := by
  have dif := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono ft)
  have ef := (tree.isAcyclic.anti ft).ncard_edgeSet_add_card_connectedComponent
  have et := tree.ncard_edgeSet_add_one; omega

/-- **Contraction gives a tree and does not identify two added edges.** Every
extending tree has exactly `c−1` added edges. The projected graph is connected,
so not one of those edges can be lost to a loop or a repeated component pair.

Source: Cameron–Kagan, [Thm. 1, proof on pp. 1–2](https://arxiv.org/pdf/2210.09009v1#page=2), contraction into the component multigraph. -/
public theorem quotient_spec [Finite V] {T : SimpleGraph V} (ft : F ≤ T) (tree : T.IsTree) :
    (quotientTree F T).IsTree ∧ Set.InjOn (Sym2.map F.connectedComponentMk)
      (T.edgeSet \ F.edgeSet) := by
  classical
  let Q := quotientTree F T; have conn := projected_connected F T tree.connected
  have eq := contracted_edges ft tree
  have upper := Set.ncard_image_le (f := Sym2.map (π F)) (s := T.edgeSet \ F.edgeSet)
  rw [← eq] at upper
  have lower := conn.card_vert_le_card_edgeSet_add_one; rw [Nat.card_coe_set_eq] at lower
  -- A connected graph on c vertices needs c−1 edges. Since precisely that
  -- many original edges remain, their images are all distinct.
  have size := extra_size ft tree; have same : Q.edgeSet.ncard = (T.edgeSet \ F.edgeSet).ncard := by
    change Q.edgeSet.ncard ≤ _ at upper; change _ ≤ Q.edgeSet.ncard + 1 at lower; omega
  refine ⟨isTree_iff_connected_and_card.mpr ⟨conn, ?_⟩, ?_⟩
  · rw [Nat.card_coe_set_eq, same]; exact size
  · exact Set.injOn_of_ncard_image_eq (eq ▸ same) (Set.toFinite _)

/-- **Fixing a quotient-tree shape.** Count only labeled spanning trees that
extend the specified forest *and* induce the given simple tree on its components.
This is a fiber of the actual contraction map, not trees of a complete multipartite
host in which the internal forest edges are absent.

Source: Cameron–Kagan, [Thm. 1, proof, p. 2](https://arxiv.org/pdf/2210.09009v1#page=2), lifting a fixed component-tree shape. -/
public abbrev Shape (F : SimpleGraph V) (Q : SimpleGraph F.ConnectedComponent) := {T :
    Extension F // quotientTree F T.val = Q}

/-- **Independent lifts of the quotient edges.** Over each actual unordered
edge of `Q` choose a labeled original pair with exactly those component endpoints.
The choices at the two ends of different edges need not be distinct.

Source: Cameron–Kagan, [Thm. 1, proof, p. 2](https://arxiv.org/pdf/2210.09009v1#page=2), multiplicity equal to the product of the two component sizes. -/
public abbrev Choices (F : SimpleGraph V) (Q : SimpleGraph F.ConnectedComponent) := (e :
    Q.edgeSet) → {d : Sym2 V // Sym2.map F.connectedComponentMk d = e.val}
private def chosen {Q : SimpleGraph F.ConnectedComponent} (s : Choices F Q) (e : Q.edgeSet) :=
    (s e).val
private lemma chosen_inj {Q : SimpleGraph F.ConnectedComponent} (s : Choices F Q) : Injective
    (chosen s) := fun e d eq => Subtype.ext (((s e).prop.symm.trans (congrArg (Sym2.map
      (π F)) eq)).trans (s d).prop)
private lemma clean {Q : SimpleGraph F.ConnectedComponent} (s : Choices F Q) {e : Q.edgeSet}
    {x y : V} (xy : chosen s e = s(x, y)) : π F x ≠ π F y := by
  intro eq
  have bad := (s e).prop
  change Sym2.map (π F) (chosen s e) = e.val at bad
  rw [xy, Sym2.map_mk, eq] at bad; exact Q.loopless.irrefl _ (Q.mem_edgeSet.mp (bad ▸ e.prop))
private def assemble {Q : SimpleGraph F.ConnectedComponent} (s : Choices F Q) :=
    F ⊔ fromEdgeSet (Set.range (chosen s))
private lemma assembled_edges {Q : SimpleGraph F.ConnectedComponent} (s : Choices F Q) :
    (assemble s).edgeSet = F.edgeSet ∪ Set.range (chosen s) := by
  rw [assemble, edgeSet_sup, edgeSet_fromEdgeSet]
  congr 1; apply Disjoint.sdiff_eq_left; apply Set.disjoint_left.mpr; rintro d ⟨e, m⟩ diag
  induction d using Sym2.inductionOn with
  | _ x y => obtain rfl := Sym2.mk_isDiag_iff.mp diag; exact clean s m rfl
private lemma disj_chosen {Q : SimpleGraph F.ConnectedComponent} (s : Choices F Q) :
    Disjoint F.edgeSet (Set.range (chosen s)) := by
  apply Set.disjoint_left.mpr; rintro d m ⟨e, eq⟩; induction d using Sym2.inductionOn with
  | _ x y => exact clean s eq (sameπ.mpr (F.mem_edgeSet.mp m).reachable)
private lemma assembled_extra {Q : SimpleGraph F.ConnectedComponent} (s : Choices F Q) :
    (assemble s).edgeSet \ F.edgeSet = Set.range (chosen s) := by
  rw [assembled_edges, Set.union_sdiff_left, (disj_chosen s).symm.sdiff_eq_left]
private lemma bridge_edge {Q : SimpleGraph F.ConnectedComponent} (s : Choices F Q) {i j} (ed :
    Q.Adj i j) : ∃ x y, π F x = i ∧ π F y = j ∧ (assemble s).Adj x y := by
  let e : Q.edgeSet := ⟨s(i, j), Q.mem_edgeSet.mpr ed⟩; let d := chosen s e
  let x := d.out.1; let y := d.out.2; have xy : s(x, y) = d := Sym2.mk_fst_out_snd_out _
  have map := (s e).prop; change Sym2.map (π F) d = s(i, j) at map; rw [← xy, Sym2.map_mk] at map
  have adj : (assemble s).Adj x y := (assemble s).mem_edgeSet.mp
    (by rw [assembled_edges]; exact Or.inr ⟨e, xy.symm⟩)
  rcases Sym2.eq_iff.mp map with ⟨xi, yj⟩ | ⟨xj, yi⟩
  · exact ⟨x, y, xi, yj, adj⟩
  · exact ⟨y, x, yi, xj, adj.symm⟩
private lemma assembled_tree [Finite V] {Q : SimpleGraph F.ConnectedComponent} (forest :
    F.IsAcyclic) (tree : Q.IsTree) (s : Choices F Q) : (assemble s).IsTree := by
  classical
  have conn := lift_connected (T := assemble s) (F :=
    F) le_sup_left tree.connected (fun ed => bridge_edge s ed)
  refine isTree_iff_connected_and_card.mpr ⟨conn, ?_⟩
  rw [Nat.card_coe_set_eq, assembled_edges, Set.ncard_union_eq (disj_chosen s) (Set.toFinite _)
    (Set.toFinite _), Set.ncard_range_of_injective (chosen_inj s)]
  have qt := tree.ncard_edgeSet_add_one; rw [← Nat.card_coe_set_eq] at qt
  have ff := forest.ncard_edgeSet_add_card_connectedComponent; omega
private lemma assembled_q [Finite V] {Q : SimpleGraph F.ConnectedComponent} (forest :
    F.IsAcyclic) (tree : Q.IsTree) (s : Choices F Q) : quotientTree F (assemble s) = Q := by
  apply edgeSet_injective
  rw [contracted_edges (F := F) (T := assemble s) le_sup_left (assembled_tree forest tree s),
    assembled_extra]
  ext e; constructor
  · rintro ⟨d, ⟨q, rfl⟩, rfl⟩; exact (s q).prop ▸ q.prop
  · intro m; let q : Q.edgeSet := ⟨e, m⟩; exact ⟨chosen s q, ⟨q, rfl⟩, (s q).prop⟩

/-- **Contraction and endpoint lifting are inverse for a finite prescribed forest.** If
`F` is acyclic and `Q` is a tree on its components, choosing a preimage for every edge of
`Q` gives exactly one labeled tree extending `F` with quotient `Q`, and conversely.

Source: Cameron–Kagan, [Thm. 1, proof, p. 2](https://arxiv.org/pdf/2210.09009v1#page=2), contraction–lifting correspondence. -/
public noncomputable def liftEquiv [Finite V] {F : SimpleGraph V} (forest : F.IsAcyclic) (Q :
    SimpleGraph F.ConnectedComponent) (tree : Q.IsTree) : Choices F Q ≃ Shape F Q := by
  classical
  let lift (s : Choices F Q) : Shape F Q := ⟨⟨assemble s, le_sup_left,
    assembled_tree forest tree s⟩, assembled_q forest tree s⟩
  apply Equiv.ofBijective lift; constructor
  · intro s t eq; have st : assemble s = assemble t := congrArg (fun z : Shape F Q => z.val.val) eq
    have sets : Set.range (chosen s) = Set.range (chosen t) := by
      rw [← assembled_extra, ← assembled_extra, st]
    funext e
    apply Subtype.ext; have m := sets ▸ (Set.mem_range_self e : chosen s e ∈ Set.range (chosen s))
    obtain ⟨d, ed⟩ := (show chosen s e ∈ Set.range (chosen t) from m)
    have mm := congrArg (Sym2.map (π F)) ed
    have de : d = e := Subtype.ext ((t d).prop.symm.trans (mm.trans (s e).prop))
    subst d; exact ed.symm
  · rintro ⟨⟨T, ft, tr⟩, shape⟩
    have eq : Q.edgeSet = Sym2.map (π F) '' (T.edgeSet \ F.edgeSet) :=
      shape ▸ contracted_edges ft tr
    have choose (e : Q.edgeSet) := (show e.val ∈ Sym2.map (π F) '' (T.edgeSet \ F.edgeSet) from
      eq ▸ e.prop)
    let sel (e : Q.edgeSet) : {d : Sym2 V // Sym2.map (π F) d = e.val} :=
      ⟨(choose e).choose, (choose e).choose_spec.2⟩
    have inR (e : Q.edgeSet) : chosen sel e ∈ T.edgeSet \ F.edgeSet := (choose e).choose_spec.1
    have all : Set.range (chosen sel) = T.edgeSet \ F.edgeSet := by
      ext d; constructor
      · rintro ⟨e, rfl⟩; exact inR e
      · intro dm
        let e : Q.edgeSet := ⟨Sym2.map (π F) d, eq ▸ ⟨d, dm, rfl⟩⟩
        exact ⟨e, (quotient_spec ft tr).2 (inR e) dm (sel e).prop⟩
    refine ⟨sel, Subtype.ext (Subtype.ext ?_)⟩
    change assemble sel = T
    apply edgeSet_injective
    rw [assembled_edges, all]
    have sub := edgeSet_mono ft
    ext e; by_cases h : e ∈ F.edgeSet <;> simp [h, Set.mem_union, fun m => sub m]
end Contraction

private noncomputable def pairFiber {F : SimpleGraph V} {i j : F.ConnectedComponent} (ne : i ≠ j) :
    (i.supp × j.supp) ≃ {d : Sym2 V // Sym2.map (π F) d = s(i, j)} := by
  let f (p : i.supp × j.supp) : {d : Sym2 V // Sym2.map (π F) d = s(i, j)} :=
    ⟨s(p.1.val, p.2.val), by rw [Sym2.map_mk, show π F p.1.val = i from
      p.1.prop, show π F p.2.val = j from p.2.prop]⟩
  apply Equiv.ofBijective f; constructor
  · intro p q e; have h := congrArg Subtype.val e
    change s(p.1.val, p.2.val) = s(q.1.val, q.2.val) at h
    rcases Sym2.eq_iff.mp h with ⟨a, b⟩ | ⟨a, _⟩
    · exact Prod.ext (Subtype.ext a) (Subtype.ext b)
    · exact (ne ((show π F p.1.val = i from p.1.prop).symm.trans ((congrArg
        (π F) a).trans q.2.prop))).elim
  · rintro ⟨d, m⟩; induction d using Sym2.inductionOn with
    | _ x y =>
      rcases Sym2.eq_iff.mp m with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨(⟨x, a⟩, ⟨y, b⟩), rfl⟩
      · exact ⟨(⟨y, b⟩, ⟨x, a⟩), Subtype.ext Sym2.eq_swap⟩

/-- **Number of lifts of a fixed component tree.** Each quotient edge between
components of orders `a` and `b` contributes `a·b` distinct choices of original
endpoints. Multiply these factors over the unordered edges of the given tree;
the value is independent of which endpoint of an edge is written first.

Source: Cameron–Kagan, [proof of Thm. 1, p. 2](https://arxiv.org/pdf/2210.09009v1#page=2), the multiplicities of the contracted multigraph. -/
public theorem shape_count [Finite V] {F : SimpleGraph V} (forest : F.IsAcyclic) (Q :
    SimpleGraph F.ConnectedComponent) (tree : Q.IsTree) [Fintype Q.edgeSet] : Nat.card
      (Shape F Q) = ∏ e : Q.edgeSet, e.val.out.1.supp.ncard * e.val.out.2.supp.ncard := by
  classical
  rw [← Nat.card_congr (liftEquiv forest Q tree)]; let _ := Fintype.ofFinite V
  change Nat.card ((e : Q.edgeSet) → {d : Sym2 V // Sym2.map (π F) d = e.val}) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]; apply Finset.prod_congr rfl; intro e _
  have nd := Q.not_isDiag_of_mem_edgeSet e.prop
  generalize h : e.val = k at *; induction k using Sym2.inductionOn with
  | _ i j =>
    have ne : i ≠ j := mt Sym2.mk_isDiag_iff.mpr nd
    rw [← Fintype.card_congr (pairFiber ne), Fintype.card_prod]
    have out := Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(i, j))
    rcases out with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> simp [Set.ncard_eq_toFinset_card',
      Nat.mul_comm]

/-- **Components of the edgeless prescription.** Every label, including each
isolated vertex, contributes a singleton component. Consequently the extension
formula specializes to the ordinary Cayley count.

Source: Cameron–Kagan, [Thm. 1, p. 1](https://arxiv.org/pdf/2210.09009v1#page=1), edgeless specialization. -/
public theorem blocks_bot [Fintype V] [DecidableEq V] : blocks (⊥ : SimpleGraph V) = univ.image
    (fun x : V => {x}) := by
  classical
  have bag0 (x : V) : bag (⊥ : SimpleGraph V) x = {x} := by
    ext y; rw [mem_bag, mem_singleton]; simp [eq_comm]
  ext A; rw [has, mem_image]; simp only [bag0, mem_univ, true_and]

/-- **A prescribed cycle rules out every spanning tree extension.** A tree cannot contain a
cycle, so the extension type is empty, even when its component sizes match those of a forest.
This implication does not require the vertex type to be finite.

Source: Cameron–Kagan, [Thm. 1, p. 1](https://arxiv.org/pdf/2210.09009v1#page=1); necessity of the forest assumption. -/
public theorem count_of_cycle {F : SimpleGraph V} (cyc : ¬F.IsAcyclic) : count F = 0 := by
  have : IsEmpty (Extension F) := ⟨fun t => cyc (t.prop.2.isAcyclic.anti t.prop.1)⟩
  exact Nat.card_of_isEmpty

/-- **A conditional edge-inclusion count without division.** Among extensions
of a nonempty forest, the fraction that also contain a specified edge joining
components of orders `a` and `b` is `(a+b)/(n·a·b)`. This multiplication identity
continues to hold when there are just two components.

Source: Cameron–Kagan, [Thm. 1, pp. 1–2](https://arxiv.org/pdf/2210.09009v1#page=1); ratio of the two forest-extension counts. -/
public theorem next_edge [Finite V] (F : SimpleGraph V) (forest : F.IsAcyclic) {x y : V}
    (sep : ¬F.Reachable x y) :
    count (F ⊔ edge x y) * Nat.card V * (bag F x).card * (bag F y).card =
      count F * ((bag F x).card + (bag F y).card) := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Nonempty V := ⟨x⟩
  let H := F ⊔ edge x y; let n := Nat.card V; let A := bag F x; let B := bag F y
  have ne : A ≠ B := mt same.mp sep
  have ms := merge_stats F (block F x) (block F y) ne (inside F x) (inside F y)
  have sz : (blocks H).card + 1 = (blocks F).card := ms.1
  have prod := rest_prod (blocks F) (block F x) (block F y) ne
  have f := scaled F forest; have h := scaled H (forest.sup_edge_of_not_reachable sep)
  change count H * n ^ 2 = n ^ (blocks H).card * (∏ C ∈ blocks H, C.card) at h
  rw [show (∏ C ∈ blocks H, C.card) = _ from ms.2] at h
  change count F * n ^ 2 = n ^ (blocks F).card * (∏ C ∈ blocks F, C.card) at f
  rw [← sz, pow_succ n (blocks H).card, ← prod] at f
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (show 0 < n from Nat.card_pos) 2)
  change count H * n * A.card * B.card * n ^ 2 = count F * (A.card + B.card) * n ^ 2
  calc
    _ = (count H * n ^ 2) * n * A.card * B.card := by ring
    _ = (count F * n ^ 2) * (A.card + B.card) := by rw [h, f]; dsimp [A, B]; ring
    _ = _ := by ring

/-- **Graph prescribed by a list of endpoint pairs.** Orientation and order do
not affect the underlying simple graph. The list supplies required edges rather
than a list of roots, weights or allowed extra edges.

Source: Cameron–Kagan, [Thm. 1, p. 1](https://arxiv.org/pdf/2210.09009v1#page=1), labeled-edge input representation. -/
@[expose] public def prescription : List (V × V) → SimpleGraph V
  | [] => ⊥
  | (x, y) :: es => prescription es ⊔ edge x y

/-- **Compute forest components from a prescribed edge list.** Start with one
singleton per vertex and merge the endpoint blocks on each step. Failure means
that an edge joins vertices already connected by earlier steps (a loop or repeated
edge is rejected as well). Successful output retains all isolated vertices.

Source: Cameron–Kagan, [contraction of forest components, p. 2](https://arxiv.org/pdf/2210.09009v1#page=2); finite component scan derived here. -/
@[expose] public def scan [Fintype V] [DecidableEq V] : List (V × V) → Option (Finset (Finset V))
  | [] => some (univ.image fun x : V => {x})
  | (x, y) :: es => do
    let P ← scan es
    let A := (P.filter (x ∈ ·)).biUnion id
    let B := (P.filter (y ∈ ·)).biUnion id
    if A = B then none else some (insert (A ∪ B) ((P.erase A).erase B))
private lemma fetch [Finite V] [DecidableEq V] (F : SimpleGraph V) (x : V) : ((blocks F).filter
    (x ∈ ·)).biUnion id = bag F x := by
  ext v; rw [mem_biUnion]; constructor
  · rintro ⟨B, bm, vm⟩; have m := mem_filter.mp bm; rw [bag_eq m.1 m.2]; exact vm
  · intro m; exact ⟨bag F x, mem_filter.mpr ⟨block F x, inside F x⟩, m⟩

/-- **A successful scan certifies acyclicity and exact components.** The returned
finite sets are the reachability classes of the actual simple graph of required
edges, not abstract component sizes supplied separately from that graph.

Source: Cameron–Kagan, [Thm. 1, pp. 1–2](https://arxiv.org/pdf/2210.09009v1#page=1); correctness of the component scan derived here. -/
public theorem scan_spec [Fintype V] [DecidableEq V] {es : List (V × V)} {P : Finset (Finset V)}
    (ok : scan es = some P) : (prescription es).IsAcyclic ∧ blocks (prescription es) = P := by
  induction es generalizing P with
  | nil => rw [scan] at ok; obtain rfl := Option.some.inj ok; exact ⟨isAcyclic_bot, blocks_bot⟩
  | cons e es ih =>
    rcases e with ⟨x, y⟩; rw [scan] at ok
    cases h : scan es with
    | none => simp [h] at ok
    | some B =>
      obtain ⟨acyc, eq⟩ := ih h; rw [h, ← eq] at ok
      simp only [bind, Option.bind, fetch] at ok
      split at ok
      · contradiction
      · rename_i ne
        obtain rfl := Option.some.inj ok
        refine ⟨acyc.sup_edge_of_not_reachable (mt same.mpr ne), ?_⟩
        exact merge_blocks _ (block _ _) (block _ _) ne (inside _ x) (inside _ y)

/-- **Read the exact extension count from a successful scan.** When at least two
blocks survive, use the forest formula. With exactly one block the prescription
is already a tree; with no labels there is no tree in Mathlib's nonempty sense.

Source: Cameron–Kagan, [Thm. 1, p. 1](https://arxiv.org/pdf/2210.09009v1#page=1), including the natural-exponent boundary cases. -/
public theorem count_of_scan [Fintype V] [DecidableEq V] {es : List (V × V)}
    {P : Finset (Finset V)}
    (ok : scan es = some P) :
    count (prescription es) = if P.card = 0 then 0 else if P.card = 1 then 1
      else (Fintype.card V) ^ (P.card - 2) * (∏ A ∈ P, A.card) := by
  obtain ⟨ac, eq⟩ := scan_spec ok; split
  · rename_i zero
    have empty : IsEmpty V := by
      refine ⟨fun v => ?_⟩
      have pos := card_pos.mpr (show (blocks (prescription es)).Nonempty from ⟨_, block _ v⟩)
      rw [eq, zero] at pos; omega
    have : IsEmpty (Extension (prescription es)) :=
      ⟨fun t => empty.elim t.prop.2.connected.nonempty.some⟩
    exact Nat.card_of_isEmpty
  · split
    · rename_i one
      exact count_tree ⟨card_connectedComponent_eq_one_iff.mp ((card_blocks _).symm.trans
        ((congrArg card eq).trans one)), ac⟩
    · rename_i ne; have sz : 2 ≤ (blocks (prescription es)).card := by rw [eq]; omega
      rw [moon _ ac sz, eq, Nat.card_eq_fintype_card]

/-- **Forest-extension formula indexed by Mathlib connected components.** The
component factors are the cardinalities of the actual vertex supports, including one
for each isolated vertex. Nothing depends on choosing or ordering representatives.

Source: J. W. Moon, *Counting Labelled Trees* (not read; unverified); Cameron–Kagan, [Thm. 1, pp. 1–2](https://arxiv.org/pdf/2210.09009v1#page=1). -/
public theorem moon_components [Finite V] (F : SimpleGraph V) [Fintype F.ConnectedComponent]
    (forest : F.IsAcyclic) (two : 2 ≤ Fintype.card F.ConnectedComponent) :
    count F = (Nat.card V) ^ (Fintype.card F.ConnectedComponent - 2) *
      (∏ c : F.ConnectedComponent, c.supp.ncard) := by
  classical
  have card := (card_blocks F).trans (Nat.card_eq_fintype_card (α := F.ConnectedComponent))
  rw [moon F forest (card ▸ two), card]; congr 1
  rw [← support_image, prod_image (support_inj F).injOn]
  apply prod_congr rfl; intro c _; exact (Set.ncard_eq_toFinset_card _ _).symm

/-- **Edgeless prescriptions recover Cayley’s spanning-tree count.** This identifies the empty
prescription with the existing matrix-tree API
for spanning subgraphs of the host; it does not count rooted forests.

Source: Cameron–Kagan, [Cayley's theorem and Thm. 1, p. 1](https://arxiv.org/pdf/2210.09009v1#page=1). -/
public theorem count_bot [Fintype V] [DecidableEq V] : count (⊥ :
    SimpleGraph V) = MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.numSpanningTrees
      (⊤ : SimpleGraph V) := by
  rw [MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.numSpanningTrees_eq_card_trees]
  apply Nat.card_congr; exact Equiv.subtypeEquivRight (fun _ => by simp)

end SimpleGraph.CayleyMoon
