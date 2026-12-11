/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.VertexConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Open ear decompositions

We work inside a fixed ambient graph: a construction starts with the edges and vertices of
one cycle, and each subsequent subgraph is the union of the previous subgraph and one open ear.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Open ear of a subgraph.** Let $H$ be a subgraph of a simple graph $G$. An open ear of $H$ is
a path in $G$ with no repeated vertex, whose two distinct endpoints belong to $H$ and whose
internal vertices lie outside $H$. A path of length one qualifies only if its edge is not already
in $H$.

Sources:
- Reinhard Diestel, *Graph Theory*, 6th ed., §1.3, p. 7.
- M. Dębski, J. Grytczuk, P. Naroski and M. Śleszyńska-Nowak, *Strongly Proper Connected
  Coloring of Graphs*, [definition before Theorem 4](https://doi.org/10.1007/s00026-023-00676-w),
  for ears meeting the preceding graph at their endpoints and partitioning the edges. Here the
  ear is relative to a specified subgraph; a one-edge ear must be a new edge. -/
structure Subgraph.IsOpenEar (H : G.Subgraph) {a b : V} (p : G.Walk a b) : Prop where
  isPath : p.IsPath
  distinct : a ≠ b
  start_mem : a ∈ H.verts
  end_mem : b ∈ H.verts
  only_ends : ∀ x ∈ p.support, x ∈ H.verts → x = a ∨ x = b
  new_edge : p.length = 1 → ¬H.Adj a b

/-- **Construction by open ears.** A subgraph admits an open ear decomposition when a finite
sequence, starting with a cycle, reaches it by adjoining an open ear to the current subgraph
at each step.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., Proposition 3.1.1, p. 63
([Chapter 3](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch3.pdf)). -/
inductive Subgraph.HasOpenEarDecomposition : G.Subgraph → Prop where
  | cycle {a : V} (c : G.Walk a a) (hc : c.IsCycle) : HasOpenEarDecomposition c.toSubgraph
  | add {H : G.Subgraph} (prev : HasOpenEarDecomposition H) {a b : V} (p : G.Walk a b)
      (hp : H.IsOpenEar p) : HasOpenEarDecomposition (H ⊔ p.toSubgraph)

-- After deletion of at most one vertex, every predicate constant along surviving edges
-- is constant on the surviving vertices. This avoids changing vertex types at every ear.
private def Robust (H : G.Subgraph) : Prop :=
  2 < H.verts.ncard ∧ ∀ (S : Set V), S.Subsingleton → ∀ (f : V → Prop),
    (∀ {a b}, H.Adj a b → a ∉ S → b ∉ S → (f a ↔ f b)) →
    ∀ a ∈ H.verts, a ∉ S → ∀ b ∈ H.verts, b ∉ S → (f a ↔ f b)

private theorem along_interval {a b : V} (p : G.Walk a b) {S : Set V} {f : V → Prop}
    (hedge : ∀ {x y}, p.toSubgraph.Adj x y → x ∉ S → y ∉ S → (f x ↔ f y))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length)
    (hs : ∀ k, i ≤ k → k ≤ j → p.getVert k ∉ S) : f (p.getVert i) ↔ f (p.getVert j) := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    exact (ih (by omega) (fun k hk hk' ↦ hs k hk (by omega))).trans
      (hedge (p.toSubgraph_adj_getVert (by omega)) (hs n hn (by omega)) (hs _ (by omega) le_rfl))

private theorem robust_cycle [Finite V] {a : V} {c : G.Walk a a} (hc : c.IsCycle) :
    Robust c.toSubgraph := by
  classical
  constructor
  · let g (i : Fin 3) : c.toSubgraph.verts :=
      ⟨c.getVert (i.val + 1), c.mem_verts_toSubgraph.mpr (c.getVert_mem_support _)⟩
    have hinj : Function.Injective g := by
      intro i j h
      have hl := hc.three_le_length
      have hval := hc.getVert_injOn (x₁ := i.val + 1) (x₂ := j.val + 1)
        (by change 1 ≤ _ ∧ _ ≤ _; omega) (by change 1 ≤ _ ∧ _ ≤ _; omega) (congrArg Subtype.val h)
      exact Fin.ext (by omega)
    rw [← Nat.card_coe_set_eq]
    have hn := Nat.card_le_card_of_injective g hinj
    rw [Nat.card_fin] at hn
    omega
  · intro S hs f he x hx hxs y hy hys
    have hxm := c.mem_verts_toSubgraph.mp hx
    have hym := c.mem_verts_toSubgraph.mp hy
    by_cases hcut : ∃ z ∈ c.support, z ∈ S
    · obtain ⟨z, hzc, hzS⟩ := hcut
      let q := c.rotate z hzc
      have hq : q.IsCycle := hc.rotate hzc
      have hsub : q.toSubgraph = c.toSubgraph := c.toSubgraph_rotate hzc
      have hed : ∀ {u v}, q.toSubgraph.Adj u v → u ∉ S → v ∉ S → (f u ↔ f v) :=
        fun huv ↦ he (hsub ▸ huv)
      have hside (u : V) (hu : u ∈ c.support) (hus : u ∉ S) : f (q.getVert 1) ↔ f u := by
        obtain ⟨i, hi, hlen⟩ := Walk.mem_support_iff_exists_getVert.mp
          ((c.mem_support_rotate_iff z hzc).mpr hu)
        change i ≤ q.length at hlen
        change q.getVert i = u at hi
        have hne : q.getVert i ≠ z := fun h ↦ hus (hi ▸ h.symm ▸ hzS)
        have hidx := mt (hq.getVert_endpoint_iff hlen).mpr hne
        rw [← hi]
        apply along_interval q hed (by omega) hlen
        intro k hk hk' hmem
        have h := (hq.getVert_endpoint_iff (by omega : k ≤ q.length)).mp (hs hmem hzS)
        omega
      exact (hside x hxm hxs).symm.trans (hside y hym hys)
    · have hside (u : V) (hu : u ∈ c.support) : f (c.getVert 0) ↔ f u := by
        obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu
        exact along_interval c he (Nat.zero_le _) hi fun k _ _ hz ↦
          hcut ⟨_, c.getVert_mem_support k, hz⟩
      exact (hside x hxm).symm.trans (hside y hym)

private theorem robust_add [Finite V] {H : G.Subgraph} (hH : Robust H) {a b : V}
    {p : G.Walk a b} (hp : H.IsOpenEar p) : Robust (H ⊔ p.toSubgraph) := by
  refine ⟨hH.1.trans_le (Set.ncard_le_ncard (le_sup_left : H ≤ H ⊔ p.toSubgraph).1), ?_⟩
  intro S hs f he x hx hxs y hy hys
  have hed : ∀ {u v}, p.toSubgraph.Adj u v → u ∉ S → v ∉ S → (f u ↔ f v) :=
    fun huv ↦ he (Or.inr huv)
  have anchor (w : V) (hw : w ∈ (H ⊔ p.toSubgraph).verts) (hws : w ∉ S) :
      ∃ t ∈ H.verts, t ∉ S ∧ (f w ↔ f t) := by
    rcases hw with hw | hw
    · exact ⟨w, hw, hws, Iff.rfl⟩
    obtain ⟨i, hi, hlen⟩ := Walk.mem_support_iff_exists_getVert.mp (p.mem_verts_toSubgraph.mp hw)
    by_cases hleft : ∀ j, j ≤ i → p.getVert j ∉ S
    · have hf := along_interval p hed (Nat.zero_le i) hlen (fun j _ hj ↦ hleft j hj)
      exact ⟨a, hp.start_mem, p.getVert_zero ▸ hleft 0 (Nat.zero_le _), by simpa [hi] using hf.symm⟩
    · obtain ⟨j, hj, hjs⟩ : ∃ j ≤ i, p.getVert j ∈ S := by simpa using hleft
      have hright (k) (hik : i ≤ k) (hkl : k ≤ p.length) : p.getVert k ∉ S := by
        intro hks
        have heq := hp.isPath.getVert_injOn (by exact hj.trans hlen) (by exact hkl) (hs hjs hks)
        have : i = j := by omega
        exact hws (hi ▸ this ▸ hjs)
      have hf := along_interval p hed hlen le_rfl hright
      exact ⟨b, hp.end_mem, p.getVert_length ▸ hright _ hlen le_rfl, by simpa [hi] using hf⟩
  obtain ⟨u, hu, hus, hxu⟩ := anchor x hx hxs
  obtain ⟨v, hv, hvs, hyv⟩ := anchor y hy hys
  exact hxu.trans ((hH.2 S hs f (fun ha ↦ he (Or.inl ha)) u hu hus v hv hvs).trans hyv.symm)

private theorem robust_of_ears [Finite V] {H : G.Subgraph} (h : H.HasOpenEarDecomposition) :
    Robust H := by
  induction h with
  | cycle c hc => exact robust_cycle hc
  | add _ _ he ih => exact robust_add ih he

private theorem vertexConnected_of_ears [Fintype V] (h : (⊤ : G.Subgraph).HasOpenEarDecomposition) :
    G.IsVertexConnected 2 := by
  classical
  obtain ⟨hcard, hrob⟩ := robust_of_ears h
  have hV : 2 < Fintype.card V := by simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hcard
  refine ⟨hV, fun s hs ↦ ?_⟩
  let U := (s : Set V)ᶜ
  have hU : Fintype.card U = Fintype.card V - s.card := by
    dsimp only [U]
    rw [Fintype.card_compl_set, ← Set.toFinset_card (s : Set V), Finset.toFinset_coe]
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  refine ⟨?_⟩
  intro x y
  let f (v : V) := ∃ hv : v ∈ U, (G.induce U).Reachable x ⟨v, hv⟩
  have hedge {a b : V} (hab : (⊤ : G.Subgraph).Adj a b) (ha : a ∉ (s : Set V))
      (hb : b ∉ (s : Set V)) : f a ↔ f b := by
    have hstep : (G.induce U).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
    exact ⟨fun ⟨_, r⟩ ↦ ⟨hb, r.trans hstep.reachable⟩,
      fun ⟨_, r⟩ ↦ ⟨ha, r.trans hstep.symm.reachable⟩⟩
  have hsub : (s : Set V).Subsingleton := fun _ ha _ hb ↦ Finset.card_le_one_iff.mp (by omega) ha hb
  have hy := (hrob _ hsub f hedge x (Set.mem_univ _) x.property y (Set.mem_univ _) y.property).mp
    (show f x from ⟨x.property, .rfl⟩)
  exact hy.choose_spec

-- Any unused edge between old vertices is itself an ear.
private theorem maximal_contains_edge {H : G.Subgraph}
    (hm : Maximal Subgraph.HasOpenEarDecomposition H)
    {a b : V} (ha : a ∈ H.verts) (hb : b ∈ H.verts) (hab : G.Adj a b) : H.Adj a b := by
  by_contra he
  have hear : H.IsOpenEar hab.toWalk := by
    refine ⟨hab.isPath_toWalk, hab.ne, ha, hb, ?_, fun _ ↦ he⟩
    intro w hw _
    simpa [hab.support_toWalk] using hw
  have hle := hm.le_of_ge (hm.1.add hab.toWalk hear) le_sup_left
  exact he ((G.subgraphOfAdj_le_iff hab H).mp (hab.toSubgraph_toWalk ▸ le_sup_right.trans hle))

-- From an edge leaving H, return to H without using its old endpoint. Stop at the first
-- vertex in H, so every internal vertex of the new path is genuinely new.
private theorem ear_of_boundary [Fintype V] (hG : G.IsVertexConnected 2) {H : G.Subgraph}
    (hH : 2 < H.verts.ncard) {a v : V} (ha : a ∈ H.verts) (hv : v ∉ H.verts) (hav : G.Adj a v) :
    ∃ (b : V) (p : G.Walk a b), H.IsOpenEar p ∧ v ∈ p.toSubgraph.verts := by
  classical
  obtain ⟨z, hz, hza⟩ := Set.exists_ne_of_one_lt_ncard (s := H.verts) (by omega) a
  let U := (↑({a} : Finset V) : Set V)ᶜ
  let v' : U := ⟨v, by simpa [U] using hav.ne.symm⟩
  let z' : U := ⟨z, by simpa [U] using hza⟩
  obtain ⟨q, hq⟩ := (hG.connected_compl_singleton (by decide) a).exists_isPath v' z'
  let r : G.Walk v z := q.map (Embedding.induce U).toHom
  have hr : r.IsPath := hq.map Subtype.val_injective
  have haR : a ∉ r.support := by
    intro h
    obtain ⟨w, _, hw⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ h)
    have hne : (w : V) ≠ a := by simpa [U] using w.property
    exact hne hw
  have hhit : {x ∈ H.verts.toFinset | x ∈ r.support}.Nonempty :=
    ⟨z, Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hz, r.end_mem_support⟩⟩
  obtain ⟨b, hb, hbr, hfirst⟩ :=
    r.exists_mem_support_forall_mem_support_imp_eq H.verts.toFinset hhit
  let t := r.takeUntil b hbr
  have hat : a ∉ t.support := fun h ↦ haR (r.support_takeUntil_subset_support hbr h)
  have hbt : b ∈ H.verts := Set.mem_toFinset.mp hb
  let p := t.cons hav
  refine ⟨b, p, ⟨(hr.takeUntil hbr).cons hat, fun he ↦ haR (he ▸ hbr), ha, hbt, ?_, ?_⟩,
    p.mem_verts_toSubgraph.mpr (List.mem_cons_of_mem a t.start_mem_support)⟩
  · intro w hw hwH
    rcases List.mem_cons.mp hw with h | h
    · exact .inl h
    · exact .inr (hfirst _ (Set.mem_toFinset.mpr hwH) h)
  · intro hlen
    have hzero : t.length = 0 := by simpa [p] using hlen
    exact (hv (t.eq_of_length_eq_zero hzero ▸ hbt)).elim

/-- **Open ear characterization of 2-connectivity.** For a finite simple graph $G$, being
$2$-vertex-connected is equivalent to admitting a construction of all its vertices and edges
from a cycle by successive additions of open ears.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., Proposition 3.1.1, p. 63
([Chapter 3](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch3.pdf)). -/
theorem isVertexConnected_two_iff_hasOpenEarDecomposition [Fintype V] (G : SimpleGraph V) :
    G.IsVertexConnected 2 ↔ (⊤ : G.Subgraph).HasOpenEarDecomposition := by
  classical
  refine ⟨fun hG ↦ ?_, vertexConnected_of_ears⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (by have := hG.card_gt; omega)
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨c, hc⟩ := hG.exists_cycle_through a
  let C := {H : G.Subgraph | H.HasOpenEarDecomposition}
  obtain ⟨H, hm⟩ := C.toFinite.exists_maximal ⟨_, Subgraph.HasOpenEarDecomposition.cycle c hc⟩
  change Maximal Subgraph.HasOpenEarDecomposition H at hm
  have hbig := (robust_of_ears hm.1).1
  have hspan (v : V) : v ∈ H.verts := by
    by_contra hmiss
    obtain ⟨u, hu⟩ := (Set.ncard_pos (s := H.verts)).mp (by omega)
    obtain ⟨p⟩ := hG.connected (by decide) u v
    obtain ⟨d, _, hleft, hright⟩ := p.exists_boundary_dart H.verts hu hmiss
    obtain ⟨b, ear, hEar, hnew⟩ := ear_of_boundary hG hbig hleft hright d.adj
    have hle := hm.le_of_ge (hm.1.add ear hEar) le_sup_left
    exact hright (hle.1 (Set.mem_union_right _ hnew))
  have heq : (⊤ : G.Subgraph) ≤ H := ⟨fun x _ ↦ hspan x,
    fun x y hxy ↦ maximal_contains_edge hm (hspan x) (hspan y) hxy⟩
  exact top_unique heq ▸ hm.1

end SimpleGraph
