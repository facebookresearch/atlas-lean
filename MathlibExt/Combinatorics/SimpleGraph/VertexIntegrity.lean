/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Vertex integrity on a finite vertex set

Delete vertices, not edges. The largest remaining component is measured on the induced
graph and has size zero when no vertex remains. Small neighbor-closed sets certify an
upper bound; disjoint connected sets larger than a cap certify a lower bound on deletions.
-/

public section

namespace SimpleGraph.VertexIntegrity

open Finset

variable {α : Type*}

/-- **Largest surviving component order.** Take the maximum cardinality of an actual
Mathlib connected component of the induced graph on the supplied vertices. The maximum
of the empty family of natural numbers is zero.

Source: Drange, Dregi and van 't Hof, [§1, p. 2](https://arxiv.org/pdf/1403.6331v2#page=2),
for the largest component in the definition of vertex integrity. -/
noncomputable def largest (G : SimpleGraph α) (V : Finset α) : ℕ := by
  classical
  letI := Fintype.ofFinite (G.induce (V : Set α)).ConnectedComponent
  exact univ.sup fun c : (G.induce (V : Set α)).ConnectedComponent => Nat.card c.supp

/-- **Integrity cost of deleting a vertex set.** Add the number deleted to the order
of the largest component left. Competitors for integrity are subsets of the vertex set.

Source: Drange, Dregi and van 't Hof, [§1, p. 2](https://arxiv.org/pdf/1403.6331v2#page=2). -/
@[expose] noncomputable def cost [DecidableEq α] (G : SimpleGraph α) (V D : Finset α) :=
  D.card + largest G (V \ D)

/-- **Path within an explicit set of labels.** Both endpoints are in the set and are
reachable in the graph it induces. No deleted or external vertex may be used in between.

Source: induced components in Drange et al., [§1](https://arxiv.org/pdf/1403.6331v2#page=2);
the explicit finite-set interface is used here. -/
@[expose] def Within (G : SimpleGraph α) (S : Finset α) (x y : α) :=
  ∃ (hx : x ∈ S) (hy : y ∈ S), (G.induce (S : Set α)).Reachable ⟨x,hx⟩ ⟨y,hy⟩

/-- **Enlarge a path's ambient graph and allowed set.** Its original vertices still
witness reachability. This permits a certificate from a subtree to be read in the whole tree.

Source: proved here for the component objective of Drange et al.,
[§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
theorem Within.mono {G H : SimpleGraph α} {S T : Finset α} {x y} (p : Within G S x y)
    (gh : G ≤ H) (st : S ⊆ T) : Within H T x y := by
  obtain ⟨hx,hy,r⟩ := p
  let f : G.induce (S : Set α) →g H.induce (T : Set α) :=
    ⟨fun z => ⟨z.val,st z.property⟩,fun h => gh h⟩
  exact ⟨_,_,r.map f⟩

/-- **Neighbor-closed small sets certify a component cap.** If each survivor lies in a
set of at most `k` labels that is closed under steps within the remaining graph, every
surviving component has at most `k` vertices. The certifying sets need not be enumerated.

Source: proved here for component order connectivity as in Drange et al.,
[§1, p. 2](https://arxiv.org/pdf/1403.6331v2#page=2). -/
theorem largest_le_of_closed (G : SimpleGraph α) (S : Finset α) (k : ℕ)
    (cover : ∀ x ∈ S, ∃ B : Finset α, x ∈ B ∧ B.card ≤ k ∧
      ∀ a ∈ B, ∀ b ∈ S, G.Adj a b → b ∈ B) : largest G S ≤ k := by
  classical
  unfold largest; apply Finset.sup_le; intro c _
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ x =>
    obtain ⟨B,hx,size,closed⟩ := cover x x.property
    let H := G.induce (S : Set α)
    have inside (y : ↥S) (r : H.Reachable x y) : y.val ∈ B := by
      rw [reachable_iff_reflTransGen] at r; induction r with
      | refl => exact hx
      | tail _ e ih => exact closed _ ih _ (Subtype.property _) e
    let f : (H.connectedComponentMk x).supp → B := fun y =>
      ⟨y.val.val,inside y.val (ConnectedComponent.exact y.property).symm⟩
    have inj : f.Injective := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : B => z.val) h))
    exact (Nat.card_le_card_of_injective f inj).trans (by simpa using size)

/-- **No surviving vertices have largest component order zero.** This includes the
empty graph and deletion of an entire carrier.

Source: empty case of the component-order objective in Drange et al.,
[§1](https://arxiv.org/pdf/1403.6331v2#page=2), with the natural-number supremum convention. -/
@[simp] theorem largest_empty (G : SimpleGraph α) : largest G ∅ = 0 := by
  exact Nat.eq_zero_of_le_zero (largest_le_of_closed G ∅ 0 (by simp))

/-- **Connected pieces cannot exceed the largest component.** A root reaching every
label inside a nonempty set witnesses a lower bound by its cardinality on any containing
induced graph.

Source: derived here for the component order of Drange et al.,
[§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
theorem card_le_largest {G : SimpleGraph α} {B S : Finset α} (sub : B ⊆ S) {r : α}
    (root : r ∈ B) (conn : ∀ x ∈ B, Within G B r x) : B.card ≤ largest G S := by
  classical
  let H := G.induce (S : Set α); let c := H.connectedComponentMk ⟨r,sub root⟩
  let f : B → c.supp := fun x => ⟨⟨x.val,sub x.property⟩,by
    obtain ⟨_,_,p⟩ := (conn x x.property).mono le_rfl sub; exact ConnectedComponent.sound p.symm⟩
  have bound := Nat.card_le_card_of_injective f (fun a b h =>
    Subtype.ext (congrArg (fun z : c.supp => z.val.val) h))
  let _ := Fintype.ofFinite H.ConnectedComponent
  have upper : Nat.card c.supp ≤ largest G S := Finset.le_sup (f := fun z => Nat.card z.supp)
    (Finset.mem_univ c)
  exact (by simpa using bound : B.card ≤ Nat.card c.supp) |>.trans upper

/-- **Disjoint oversized connected pieces certify a lower bound on deletions.** Every
feasible deletion must hit every piece, and pairwise disjointness charges distinct
vertices. This lower bound applies to graphs independently of the tree algorithm.

Source: packing argument proved here for the cap problem of Drange et al.,
[§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
theorem packing_le [DecidableEq α] {G : SimpleGraph α} {V D : Finset α} {k}
    (ok : largest G (V \ D) ≤ k)
    (P : List (Finset α)) (dis : P.Pairwise Disjoint)
    (good : ∀ B ∈ P, B ⊆ V ∧ k < B.card ∧ ∃ r ∈ B, ∀ x ∈ B, Within G B r x) :
    P.length ≤ D.card := by
  classical
  have hits (B) (m : B ∈ P) : ∃ x ∈ B, x ∈ D := by
    by_contra! miss; obtain ⟨sub,big,r,hr,reach⟩ := good B m
    have live : B ⊆ V \ D := fun x h => mem_sdiff.mpr ⟨sub h,miss x h⟩
    exact (big.not_ge ((card_le_largest live hr reach).trans ok))
  have count (L : List (Finset α)) (sep : L.Pairwise Disjoint) (E : Finset α)
      (hit : ∀ B ∈ L, ∃ x ∈ B, x ∈ E) : L.length ≤ E.card := by
    induction L generalizing E with
    | nil => exact Nat.zero_le _
    | cons B L ih =>
      obtain ⟨x,xb,xe⟩ := hit B (.head _); obtain ⟨apart,tail⟩ := List.pairwise_cons.mp sep
      have q := ih tail (E.erase x) (by
        intro C m; obtain ⟨y,yc,ye⟩ := hit C (.tail _ m)
        refine ⟨y,yc,mem_erase.mpr ⟨?_,ye⟩⟩; intro eq; subst y
        exact Finset.disjoint_left.mp (apart C m) xb yc)
      rw [card_erase_of_mem xe] at q; have := card_pos.mpr ⟨x,xe⟩
      simp only [List.length_cons]; omega
  exact count P dis D hits

/-- **Induced adjacency determines the component-order objective.** Changing edges
outside the finite carrier does not affect the maximum component size on that carrier.

Source: follows from the induced graph in Drange et al.,
[§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
theorem largest_congr {G H : SimpleGraph α} (S : Finset α)
    (same : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ H.Adj x y) : largest G S = largest H S := by
  classical
  let Φ (T : SimpleGraph ↥S) := by
    letI := Fintype.ofFinite T.ConnectedComponent
    exact univ.sup fun c : T.ConnectedComponent => Nat.card c.supp
  change Φ _ = Φ _; congr 1; ext x y; exact same x x.property y y.property

/-- **A finite nonempty induced forest has a peelable vertex.** Some vertex has at
most one neighbor in the remaining carrier. Isolated vertices are included, so this
applies to disconnected forests as well as trees.

Source: elementary forest edge count and handshaking; used here to construct the tree
input for the vertex-integrity objective in Drange et al., [§1](https://arxiv.org/pdf/1403.6331v2#page=2). -/
theorem exists_peelable (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α)
    (ac : G.IsAcyclic) (nonempty : S.Nonempty) : ∃ x ∈ S, (S.filter (G.Adj x)).card ≤ 1 := by
  classical
  let H := G.induce (S : Set α); obtain ⟨v,hv⟩ := nonempty
  let _ : Nonempty ↥S := ⟨⟨v,hv⟩⟩
  have eq (x : ↥S) : (S.filter (G.Adj x.val)).card = H.degree x := by
    let f : ↥S ↪ α := ⟨Subtype.val,Subtype.val_injective⟩
    have image : (H.neighborFinset x).map f = S.filter (G.Adj x.val) := by
      ext y; simp only [mem_map,mem_filter,mem_neighborFinset]
      constructor
      · rintro ⟨z,edge,rfl⟩; exact ⟨z.property,edge⟩
      · rintro ⟨m,edge⟩; exact ⟨⟨y,m⟩,edge,rfl⟩
    rw [← image,card_map,card_neighborFinset_eq_degree]
  by_contra! dense
  have twice : ∑ _x : ↥S, 2 ≤ ∑ x : ↥S, H.degree x := Finset.sum_le_sum (fun x _ =>
    by have h := dense x.val x.property; rw [eq x] at h; omega)
  have edgeBound := (ac.induce (S : Set α)).ncard_edgeSet_add_one_le_card
  change H.edgeSet.ncard + 1 ≤ Nat.card ↥S at edgeBound
  change Nat.card H.edgeSet + 1 ≤ Nat.card ↥S at edgeBound
  rw [Nat.card_eq_fintype_card,← H.edgeFinset_card,Nat.card_eq_fintype_card] at edgeBound
  have final : (∑ _x : ↥S, 2) ≤ 2 * H.edgeFinset.card :=
    twice.trans_eq H.sum_degrees_eq_twice_card_edges
  simp only [Finset.sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at final
  omega

end SimpleGraph.VertexIntegrity
