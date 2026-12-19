/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import MathlibExt.Combinatorics.Matching.EndpointDeletion
import MathlibExt.Combinatorics.Matching.GallaiEdmonds
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Pairing incident edges and maximum matchings of line graphs

Give each edge to one endpoint. Switching the owner of an edge to its other endpoint
toggles both endpoint parities. A minimum depth-weighted parity potential therefore
leaves every bucket even except possibly the root bucket of each component. Pair the
edges in each bucket in their common endpoint's clique of the line graph.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Matching

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

/-- **Component containing a graph edge.** Both endpoints lie in this component; in
particular it does not matter which endpoint of the unordered pair is read first.

Source: Abreu et al., [§2, p. 3](https://arxiv.org/pdf/1910.01553v2#page=3), for the
incident-edge presentation of the line graph. The component bookkeeping is used here. -/
noncomputable def edgeComponent (G : SimpleGraph V) (e : G.edgeSet) : G.ConnectedComponent :=
  G.connectedComponentMk e.val.out.1

private lemma component_of_mem (e : G.edgeSet) {v : V} (mem : v ∈ e.val) :
    G.connectedComponentMk v = edgeComponent G e := by
  have h := e.val.mk_fst_out_snd_out
  have adj : G.Adj e.val.out.1 e.val.out.2 := (G.mem_edgeSet).mp (by rw [h]; exact e.property)
  rw [← h] at mem
  obtain eq | eq := Sym2.mem_iff.mp mem
  · rw [eq]; rfl
  · rw [eq]; exact ConnectedComponent.sound adj.symm.reachable

/-- **Original edge count of a component.** Count edges, not vertices, of the base graph.
An isolated vertex contributes zero.

Source: Abreu et al., [§2, p. 3](https://arxiv.org/pdf/1910.01553v2#page=3), for the role
of the edge count in the connected case. The componentwise formula is proved here. -/
noncomputable def componentEdgeCount (G : SimpleGraph V) (c : G.ConnectedComponent) : ℕ :=
  {e : G.edgeSet | edgeComponent G e = c}.ncard

private noncomputable def bucket {A B : Type*} [Fintype A] (f : A → B) (v : B) : Finset A :=
  by classical exact univ.filter (fun e => f e = v)

private theorem mb {A B : Type*} [Fintype A] {f : A → B} {v : B} {e : A} :
    e ∈ bucket f v ↔ f e = v := by classical simp [bucket]

-- For a change of owner at e, count the stationary part in univ.erase e first.
open Classical in
private theorem load_change {A B : Type*} [Fintype A]
    (f g : A → B) (e : A) (v : B) (away : ∀ j, j ≠ e → f j = g j) :
    (bucket f v).card + (if g e = v then 1 else 0) =
      (bucket g v).card + (if f e = v then 1 else 0) := by
  classical
  have split (k : A → B) : (bucket k v).card =
      ((univ.erase e).filter (fun j => k j = v)).card + (if k e = v then 1 else 0) := by
    unfold bucket
    conv_lhs => rw [← Finset.insert_erase (mem_univ e)]
    rw [filter_insert]; by_cases h : k e = v <;> simp [h]
  have same : ((univ.erase e).filter fun j => f j = v) =
      ((univ.erase e).filter fun j => g j = v) := by
    ext j; by_cases h : j = e <;> simp_all
  rw [split f, split g, same]; omega

-- An edge points to one of its two owners; choose a labeling minimizing the sum of
-- depths of vertices that currently own an odd number of edges.
private theorem even_off_roots [Finite V] [Fintype G.edgeSet]
    (root : G.ConnectedComponent → V) (hr : ∀ c, G.connectedComponentMk (root c) = c) :
    ∃ f : G.edgeSet → V, (∀ e, f e ∈ e.val) ∧
      ∀ v, v ≠ root (G.connectedComponentMk v) → Even (bucket f v).card := by
  classical
  let _ := Fintype.ofFinite V
  let depth (v : V) := G.dist v (root (G.connectedComponentMk v))
  let weight (f : G.edgeSet → V) (v : V) := if Odd (bucket f v).card then depth v else 0
  let cost (f : G.edgeSet → V) := ∑ v, weight f v
  have ex : ∃ n, ∃ f : G.edgeSet → V, (∀ e, f e ∈ e.val) ∧ cost f = n :=
    ⟨_,fun e => e.val.out.1,fun e => e.val.out_fst_mem,rfl⟩
  obtain ⟨f, good, hf⟩ := Nat.find_spec ex
  refine ⟨f,good,?_⟩
  intro x nonroot
  by_contra notEven
  have ox := Nat.not_even_iff_odd.mp notEven
  have reach : G.Reachable x (root (G.connectedComponentMk x)) :=
    ConnectedComponent.exact (hr _).symm
  obtain ⟨p,hp⟩ := reach.exists_walk_length_eq_dist
  have neighbor : ∃ y, G.Adj x y ∧ depth y < depth x := by
    have step {u t : V} (q : G.Walk u t) (ne : u ≠ t) :
        ∃ y, G.Adj u y ∧ G.dist y t < q.length := by
      cases q with
      | nil => exact (ne rfl).elim
      | cons h q => exact ⟨_, h, (SimpleGraph.dist_le q).trans_lt (Nat.lt_succ_self _)⟩
    obtain ⟨y,xy,le⟩ := step p nonroot
    exact ⟨y,xy,by simpa only [depth, ← ConnectedComponent.sound xy.reachable, hp] using le⟩
  obtain ⟨y,xy,closer⟩ := neighbor
  let e : G.edgeSet := ⟨s(x,y),xy⟩
  have ends : f e = x ∨ f e = y := Sym2.mem_iff.mp (good e)
  let other := if f e = x then y else x
  let g := Function.update f e other
  have ge : g e = other := Function.update_self ..
  have away (j : G.edgeSet) (ne : j ≠ e) : g j = f j := Function.update_of_ne ne ..
  have legal (j : G.edgeSet) : g j ∈ j.val := by
    by_cases eq : j = e
    · subst j; rw [ge]; change other ∈ s(x,y); dsimp [other]; split <;> simp
    · rw [away _ eq]; exact good j
  have hcount (v : V) := load_change g f e v away
  have nx : ¬Odd (bucket g x).card := by
    have h := hcount x; rw [ge] at h
    rcases ends with a | a <;> simp [other,a,xy.ne.symm] at h <;>
      rw [Nat.odd_iff] at ox ⊢ <;> omega
  have ident (v : V) (vx : v ≠ x) (vy : v ≠ y) : weight g v = weight f v := by
    have h := hcount v; rw [ge] at h
    rcases ends with a | a <;> simp [other,a,xy.ne.symm,vx.symm,vy.symm] at h <;>
      simp [weight,h]
  have delta : weight g x + weight g y < weight f x + weight f y := by
    simp only [weight, nx, ox, ite_false, ite_true]; split <;> split <;> omega
  let rest := (univ.erase x).erase y
  have restEq : (∑ v ∈ rest, weight g v) = ∑ v ∈ rest, weight f v := by
    apply sum_congr rfl; intro v hv
    exact ident v (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1
  have sumEq (k : G.edgeSet → V) : cost k =
      (∑ v ∈ rest, weight k v) + weight k y + weight k x := by
    have a := sum_erase_add (univ : Finset V) (weight k) (mem_univ x)
    have b := sum_erase_add (univ.erase x) (weight k) (mem_erase.mpr ⟨xy.ne.symm,mem_univ y⟩)
    exact a.symm.trans (congrArg (· + weight k x) b.symm)
  have min := Nat.find_min' ex (show ∃ k, (∀ e, k e ∈ e.val) ∧ cost k = cost g from ⟨g,legal,rfl⟩)
  rw [← hf, sumEq f, sumEq g, restEq] at min
  omega

private theorem same_component {e j : G.edgeSet} (adj : G.lineGraph.Adj e j) :
    edgeComponent G e = edgeComponent G j := by
  obtain ⟨_,v,he,hj⟩ := lineGraph_adj_iff_exists.mp adj
  exact (component_of_mem e he).symm.trans (component_of_mem j hj)

-- Only the root bucket in each component can have an unpaired member.
open Classical in
private theorem pairing_at [Finite V] [Fintype G.edgeSet]
    (root : G.ConnectedComponent → V) (hr : ∀ c, G.connectedComponentMk (root c) = c) :
    ∃ M : G.lineGraph.Subgraph, M.IsMatching ∧ (∀ c : G.ConnectedComponent,
      ((bucket (edgeComponent G) c).filter (fun e => e ∉ M.verts)).card ≤ 1) ∧
      ∀ e : G.edgeSet, e ∉ M.verts → root (edgeComponent G e) ∈ e.val := by
  classical
  obtain ⟨f,valid,even⟩ := even_off_roots root hr
  choose A sub size using fun v : V =>
    exists_subset_card_eq (s := bucket f v) (n := 2 * ((bucket f v).card / 2)) (by omega)
  have clique (v : V) : G.lineGraph.IsClique (A v : Set G.edgeSet) := by
    intro e he j hj ne
    refine lineGraph_adj_iff_exists.mpr ⟨ne,v,?_,?_⟩
    · exact mb.mp (sub v he) ▸ valid e
    · exact mb.mp (sub v hj) ▸ valid j
  have ec (v : V) : Even (A v : Set G.edgeSet).ncard := by
    rw [Set.ncard_coe_finset, size]; exact even_two_mul _
  choose P verts matchP using fun v =>
    ((clique v).even_iff_exists_isMatching (Set.toFinite _)).mp (ec v)
  let M := ⨆ v, P v
  have disj : Pairwise fun i j => Disjoint (P i).support (P j).support := by
    intro i j ne; rw [(matchP i).support_eq_verts, (matchP j).support_eq_verts, verts, verts]
    apply Set.disjoint_left.mpr
    exact fun _ hi hj => ne ((mb.mp (sub i hi)).symm.trans (mb.mp (sub j hj)))
  have covered {e : G.edgeSet} {v : V} (h : e ∈ A v) : e ∈ M.verts := by
    change e ∈ (⨆ v, P v).verts
    rw [Subgraph.verts_iSup]; exact Set.mem_iUnion.mpr ⟨v, verts v ▸ h⟩
  have atRoot (e : G.edgeSet) (uncovered : e ∉ M.verts) : f e = root (edgeComponent G e) := by
    by_contra bad
    have ev := even (f e) (by simpa only [component_of_mem e (valid e)] using bad)
    obtain ⟨k,hk⟩ := ev
    have all := eq_of_subset_of_card_le (sub (f e)) (by rw [size]; omega)
    exact uncovered (covered (show e ∈ A (f e) by rw [all]; exact mb.mpr rfl))
  refine ⟨M, Subgraph.IsMatching.iSup matchP disj, ?_, fun e he => atRoot e he ▸ valid e⟩
  intro c
  have inc : ((bucket (edgeComponent G) c).filter (fun e => e ∉ M.verts)) ⊆
      bucket f (root c) \ A (root c) := by
    intro e he
    obtain ⟨comp,uncovered⟩ := mem_filter.mp he
    exact mem_sdiff.mpr ⟨mb.mpr ((atRoot e uncovered).trans (congrArg root (mb.mp comp))),
      fun a => uncovered (covered a)⟩
  have le := card_le_card inc
  rw [card_sdiff_of_subset (sub _), size] at le
  omega

open Classical in
private theorem pairing [Finite V] [Fintype G.edgeSet] :
    ∃ M : G.lineGraph.Subgraph, M.IsMatching ∧ ∀ c : G.ConnectedComponent,
      ((bucket (edgeComponent G) c).filter (fun e => e ∉ M.verts)).card ≤ 1 := by
  obtain ⟨M,hm,one,_⟩ := pairing_at (G := G) (fun c => c.nonempty_supp.choose)
    (fun c => c.nonempty_supp.choose_spec)
  exact ⟨M,hm,one⟩

-- Count matched vertices independently in each component of the original graph.
open Classical in
private theorem counts [Finite V] [Fintype G.edgeSet] [Fintype G.ConnectedComponent]
    (M : G.lineGraph.Subgraph) (hm : M.IsMatching) :
    ∃ count : G.ConnectedComponent → ℕ,
      (∀ c, count c = ((bucket (edgeComponent G) c).filter (fun e => e ∈ M.verts)).card) ∧
      (∀ c, Even (count c)) ∧ 2 * M.edgeSet.ncard = ∑ c, count c := by
  classical
  let A (c : G.ConnectedComponent) := (bucket (edgeComponent G) c).filter (fun e => e ∈ M.verts)
  refine ⟨fun c => (A c).card, fun _ => rfl, ?_, ?_⟩
  · intro c
    let N := M.induce (A c : Set G.edgeSet)
    have m : N.IsMatching := by
      intro e he
      obtain ⟨comp, inM⟩ := mem_filter.mp (show e ∈ A c from he)
      obtain ⟨j,ej,uniq⟩ := hm inM
      have j_in : j ∈ A c := mem_filter.mpr ⟨mb.mpr ((same_component (M.adj_sub ej)).symm.trans
        (mb.mp comp)), M.edge_vert (M.adj_symm ej)⟩
      exact ⟨j, ⟨he,j_in,ej⟩, fun k hk => uniq k hk.2.2⟩
    have eq : (A c).card = N.verts.ncard := (Set.ncard_coe_finset (A c)).symm
    change Even (A c).card
    rw [eq, GallaiEdmonds.matching_verts_ncard_eq _ m]; exact even_two_mul _
  · rw [← GallaiEdmonds.matching_verts_ncard_eq _ hm, Set.ncard_eq_toFinset_card']
    have eq := card_eq_sum_card_fiberwise (f := edgeComponent G) (s := M.verts.toFinset)
      (t := univ) (fun _ _ => mem_univ _)
    rw [eq]; apply sum_congr rfl; intro c _; apply congrArg Finset.card
    ext e; simp [A, bucket, and_comm]

private theorem card_bucket [Fintype G.edgeSet] (c : G.ConnectedComponent) :
    (bucket (edgeComponent G) c).card = componentEdgeCount G c := by
  classical
  unfold componentEdgeCount; rw [Set.ncard_eq_toFinset_card]; congr 1; ext e; simp [mb]

/-- **Pair incident edges with each odd component's leftover touching a prescribed root.**
Choose any vertex in each component. There is a matching of the line graph leaving
exactly the parity of the component edge count uncovered there, and every uncovered
edge is incident to its component's chosen vertex. This prescribes a vertex, not the
particular leftover edge.

Source: Abreu et al., [§2, p. 3](https://arxiv.org/pdf/1910.01553v2#page=3), for the connected
even-size decomposition into two-edge paths. The rooted odd-size refinement is proved here. -/
theorem exists_lineGraphPairing_at_roots [Finite V] (root : G.ConnectedComponent → V)
    (hr : ∀ c, root c ∈ c.supp) : ∃ M : G.lineGraph.Subgraph, M.IsMatching ∧
      (∀ c, {e : G.edgeSet | edgeComponent G e = c ∧ e ∉ M.verts}.ncard =
        componentEdgeCount G c % 2) ∧
      ∀ e : G.edgeSet, e ∉ M.verts → root (edgeComponent G e) ∈ e.val := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  let _ := Fintype.ofFinite G.ConnectedComponent
  obtain ⟨M,hm,one,whereAt⟩ := pairing_at root hr
  obtain ⟨count,eq,ev,_⟩ := counts M hm
  refine ⟨M,hm,?_,whereAt⟩; intro c
  have card : {e : G.edgeSet | edgeComponent G e = c ∧ e ∉ M.verts}.ncard =
      ((bucket (edgeComponent G) c).filter (fun e => e ∉ M.verts)).card := by
    rw [Set.ncard_eq_toFinset_card]; congr 1; ext e; simp [mb]
  rw [card]
  have balance := card_filter_add_card_filter_not (s := bucket (edgeComponent G) c)
    (fun j => j ∈ M.verts)
  rw [← eq, card_bucket] at balance
  obtain ⟨k,hk⟩ := ev c; have := one c; omega

/-- **Maximum matching number of a line graph.** For each connected component of the
original finite graph, halve its number of edges, rounding down *in that component*,
and sum. This counts disjoint pairs of incident edges, not a matching in the base graph.

Source: Abreu, Gauci, Labbate, Mazzuoccolo and Zerafa,
[§2, p. 3](https://arxiv.org/pdf/1910.01553v2#page=3), for a connected even-size graph's
partition into two-edge paths and its equivalence to a perfect line-graph matching.
The componentwise maximum formula is proved here. -/
theorem matchingNum_lineGraph [Finite V] [Fintype G.ConnectedComponent] :
    matchingNum G.lineGraph = ∑ c : G.ConnectedComponent, componentEdgeCount G c / 2 := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  obtain ⟨M,hm⟩ := exists_maximum_matching G.lineGraph
  obtain ⟨N,hn,one⟩ := pairing (G := G)
  have upper (P : G.lineGraph.Subgraph) (hP : P.IsMatching) :
      P.edgeSet.ncard ≤ ∑ c, componentEdgeCount G c / 2 := by
    obtain ⟨count,eq,ev,total⟩ := counts P hP
    have each (c) : count c ≤ 2 * (componentEdgeCount G c / 2) := by
      obtain ⟨k,hk⟩ := ev c
      have le := card_le_card (filter_subset (fun e => e ∈ P.verts) (bucket (edgeComponent G) c))
      rw [← eq, card_bucket] at le; omega
    have le := sum_le_sum (s := univ) (fun c _ => each c)
    rw [← total, ← mul_sum] at le; omega
  have best : N.edgeSet.ncard = ∑ c, componentEdgeCount G c / 2 := by
    obtain ⟨count,eq,ev,total⟩ := counts N hn
    have each (c) : count c = 2 * (componentEdgeCount G c / 2) := by
      obtain ⟨k,hk⟩ := ev c
      have balance := card_filter_add_card_filter_not (s := bucket (edgeComponent G) c)
        (fun e => e ∈ N.verts)
      rw [← eq, card_bucket] at balance
      have := one c; omega
    simp_rw [each] at total; rw [← mul_sum] at total; omega
  exact le_antisymm (hm.ncard_eq_matchingNum ▸ upper M hm.1)
    (best ▸ ncard_le_matchingNum hn)

/-- **A line graph has a perfect matching exactly when every component has even edge count.**
Equivalently, all edges can be partitioned into two-edge paths. Even total
edge count alone does not suffice for a disconnected graph.

Source: Abreu et al., [§2, p. 3](https://arxiv.org/pdf/1910.01553v2#page=3), for the
connected criterion. The componentwise criterion includes isolated vertices. -/
theorem lineGraph_hasPerfectMatching_iff [Finite V] :
    (∃ M : G.lineGraph.Subgraph, M.IsPerfectMatching) ↔ ∀ c, Even (componentEdgeCount G c) := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  let _ := Fintype.ofFinite G.ConnectedComponent
  constructor
  · rintro ⟨M,hm,span⟩ c
    obtain ⟨count,eq,ev,_⟩ := counts M hm
    have e := ev c; rw [eq] at e
    simpa only [span.verts_eq_univ, Set.mem_univ, filter_true, card_bucket] using e
  · intro all; obtain ⟨M,hm,one⟩ := pairing (G := G)
    obtain ⟨count,eq,ev,_⟩ := counts M hm
    refine ⟨M,hm,?_⟩; intro e
    let c := edgeComponent G e
    have balance := card_filter_add_card_filter_not (s := bucket (edgeComponent G) c)
      (fun j => j ∈ M.verts)
    rw [← eq, card_bucket] at balance
    obtain ⟨k,hk⟩ := ev c; obtain ⟨m,hc⟩ := all c; have := one c
    by_contra absent
    have pos := Finset.card_pos.mpr (show ((bucket (edgeComponent G) c).filter
        (fun e => e ∉ M.verts)).Nonempty from ⟨e,mem_filter.mpr ⟨mb.mpr rfl,absent⟩⟩)
    omega

private lemma count_of_connected (h : G.Connected) (c : G.ConnectedComponent) :
    componentEdgeCount G c = G.edgeSet.ncard := by
  let _ := h.preconnected.subsingleton_connectedComponent
  have all : {e : G.edgeSet | edgeComponent G e = c} = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  rw [componentEdgeCount, all, Set.ncard_univ, Nat.card_coe_set_eq]

/-- **Connected case of the incident-edge pairing formula.** A connected finite graph
with `m` edges admits exactly `m / 2` pairs in a maximum matching of its line graph.
If `m` is odd the unmatched edge may touch any prescribed vertex, as in the rooted result.

Source: Abreu et al., [§2, p. 3](https://arxiv.org/pdf/1910.01553v2#page=3), for the
even-size case. The formula including odd size follows here. -/
theorem matchingNum_lineGraph_of_connected [Finite V] (h : G.Connected) :
    matchingNum G.lineGraph = G.edgeSet.ncard / 2 := by
  classical
  let _ := Fintype.ofFinite G.ConnectedComponent
  let _ := h.preconnected.subsingleton_connectedComponent
  obtain ⟨r⟩ := h.nonempty
  let c := G.connectedComponentMk r
  rw [matchingNum_lineGraph, sum_eq_single_of_mem c (mem_univ _) (fun b _ ne =>
    (ne (Subsingleton.elim b c)).elim), count_of_connected h]

/-- **An even number of edges in a connected graph can be paired into adjacent pairs.**
Precisely when its edge count is even, the line graph has a perfect matching. The empty
edge family of a single isolated vertex is allowed.

Source: Abreu et al., [§2, pp. 3–4](https://arxiv.org/pdf/1910.01553v2#page=3), for the
connected even-size criterion and its formulation as a decomposition into two-edge paths. -/
theorem lineGraph_hasPerfectMatching_iff_of_connected [Finite V] (h : G.Connected) :
    (∃ M : G.lineGraph.Subgraph, M.IsPerfectMatching) ↔ Even G.edgeSet.ncard := by
  rw [lineGraph_hasPerfectMatching_iff]
  obtain ⟨r⟩ := h.nonempty
  simp only [count_of_connected h]; exact ⟨fun all => all (G.connectedComponentMk r),fun e _ => e⟩

end MathlibExt.Combinatorics.Matching
