/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.GraphFiltrationDefs
import Domains.Biology.Neuroscience.BettiMonotonicity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Sym.Card
import Mathlib.Order.Fin.Tuple
import Mathlib.Topology.Order.OrderClosed

/-!
# Graph filtration and Betti curves

In vertex coordinates the transpose of the edge boundary kills exactly the functions constant
on connected components. Sorting the positive edge weights then gives the half-open intervals
on which the threshold graph, and hence its Betti numbers, are constant.
-/

@[expose] public section

namespace WantedExt.Biology.GraphFiltrationWanted

open MathlibExt.Topology.TDA Matrix

private abbrev EdgeFace {V : Type*} (G : SimpleGraph V) :=
  {s : Finset V // s ∈ graphComplex G ∧ s.card = 2}

private noncomputable def extendEdges {V : Type*} (G : SimpleGraph V) :
    (EdgeFace G → ZMod 2) →ₗ[ZMod 2] (Finset V → ZMod 2) := by
  classical
  exact
    { toFun := fun c s => if h : s ∈ graphComplex G ∧ s.card = 2 then c ⟨s, h⟩ else 0
      map_add' := fun c d => by
        funext s
        by_cases h : s ∈ graphComplex G ∧ s.card = 2 <;> simp [h]
      map_smul' := fun a c => by
        funext s
        by_cases h : s ∈ graphComplex G ∧ s.card = 2 <;> simp [h] }

private theorem range_extendEdges {V : Type*} (G : SimpleGraph V) :
    LinearMap.range (extendEdges G) = chains (graphComplex G) 1 := by
  classical
  ext c
  constructor
  · rintro ⟨b, rfl⟩ s hs
    by_contra h
    exact hs (by simp [extendEdges, show ¬(s ∈ graphComplex G ∧ s.card = 2) from h])
  · intro hc
    refine ⟨fun e => c e.val, funext fun s => ?_⟩
    by_cases hs : s ∈ graphComplex G ∧ s.card = 2
    · simp [extendEdges, hs]
    · have hzero : c s = 0 := by by_contra h; exact hs (hc s h)
      simp [extendEdges, hs, hzero]

private theorem extendEdges_single {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (e : EdgeFace G) :
    extendEdges G (Pi.single e 1) = Pi.single e.val 1 := by
  classical
  funext s
  by_cases hs : s = e.val
  · subst s
    simp [extendEdges, e.property]
  · by_cases h : s ∈ graphComplex G ∧ s.card = 2
    · have hne : (⟨s, h⟩ : EdgeFace G) ≠ e := fun he => hs (congrArg Subtype.val he)
      simp [extendEdges, h, hs, hne]
    · simp [extendEdges, h, hs]

private theorem boundary_edge_column {V : Type*} [Fintype V] [DecidableEq V] {a b : V}
    (hab : a ≠ b) :
    (fun x : V => boundary (Pi.single ({a, b} : Finset V) (1 : ZMod 2)) {x}) =
      Pi.single a 1 + Pi.single b 1 := by
  classical
  have pair (v x : V) : ({v, x} : Finset V) = {a, b} ↔
      v = a ∧ x = b ∨ v = b ∧ x = a := by
    rw [← Finset.coe_inj]
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      (Set.pair_eq_pair_iff (x := v) (y := x) (z := a) (w := b))
  funext x
  change (if ({x} : Finset V) = ∅ then (0 : ZMod 2) else
    ∑ v ∈ ({x} : Finset V)ᶜ, (Pi.single ({a, b} : Finset V) 1 : Finset V → ZMod 2) {v, x}) = _
  by_cases ha : x = a
  · subst x
    simp [Pi.single_apply, pair, hab, Ne.symm hab]
  · by_cases hb : x = b
    · subst x
      simp [Pi.single_apply, pair, hab, Ne.symm hab]
    · simp [pair, ha, hb]

private noncomputable def incidence {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Matrix V (EdgeFace G) (ZMod 2) := by
  classical
  exact LinearMap.toMatrix' ((LinearMap.funLeft (ZMod 2) (ZMod 2) fun x : V => ({x} : Finset V))
    ∘ₗ boundary ∘ₗ extendEdges G)

private theorem incidence_pair {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (e : EdgeFace G) {a b : V} (hab : a ≠ b) (he : e.val = {a, b}) :
    (incidence G).col e = Pi.single a 1 + Pi.single b 1 := by
  classical
  change (fun x : V => boundary (extendEdges G (Pi.single e 1)) {x}) = _
  rw [extendEdges_single G e, he, boundary_edge_column hab]

open Classical in
private theorem incidence_rank {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (incidence G).rank = Module.finrank (ZMod 2) (boundaries (graphComplex G) 0) := by
  classical
  let R := LinearMap.funLeft (ZMod 2) (ZMod 2) fun x : V => ({x} : Finset V)
  let B := boundaries (graphComplex G) 0
  have inj : Function.Injective (R.domRestrict B) := by
    intro c d heq
    apply Subtype.ext
    funext s
    by_cases hs : s.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs
      exact congrFun heq v
    · have vanish (b : B) : b.val s = 0 := by
        by_contra hn
        exact hs (((boundaries_le_cycles _ _ b.property).1 s hn).2)
      rw [vanish c, vanish d]
  change Module.finrank (ZMod 2) (LinearMap.range
    (Matrix.toLin' (LinearMap.toMatrix' (R ∘ₗ boundary ∘ₗ extendEdges G)))) = _
  rw [Matrix.toLin'_toMatrix', LinearMap.range_comp, LinearMap.range_comp, range_extendEdges]
  change Module.finrank (ZMod 2) (B.map R) = _
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj inj]

private theorem edgeFace_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) : ({a, b} : Finset V) ∈ graphComplex G ∧ ({a, b} : Finset V).card = 2 := by
  refine ⟨⟨by simp, by simp [hab.ne], ?_⟩, by simp [hab.ne]⟩
  intro x hx y hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact hab
  · exact hab.symm
  · exact (hxy rfl).elim

private theorem incidence_ker {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    LinearMap.ker (incidence G).transpose.mulVecLin =
      LinearMap.range (LinearMap.funLeft (ZMod 2) (ZMod 2) G.connectedComponentMk) := by
  classical
  ext f
  have entry (e : EdgeFace G) {a b : V} (hab : a ≠ b) (he : e.val = {a, b}) :
      (incidence G).transpose.mulVecLin f e = f a + f b := by
    change ((incidence G).col e) ⬝ᵥ f = _
    rw [incidence_pair G e hab he, add_dotProduct]
    simp
  constructor
  · intro hf
    have adj {a b : V} (hab : G.Adj a b) : f a = f b := by
      let e : EdgeFace G := ⟨{a, b}, edgeFace_pair hab⟩
      apply CharTwo.add_eq_zero.mp
      exact (entry e hab.ne rfl).symm.trans (congrFun (LinearMap.mem_ker.mp hf) e)
    refine ⟨Quot.lift f ?_, rfl⟩
    rintro a b ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (adj h).trans ih
  · rintro ⟨g, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext e
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp e.property.2
    have hadj := e.property.1.2.2 a (by simp [he]) b (by simp [he]) hab
    rw [entry e hab he]
    change g (G.connectedComponentMk a) + g (G.connectedComponentMk b) = 0
    rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj,
      CharTwo.add_self_eq_zero]

private theorem graph_betti {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    betti (graphComplex G) 0 = Nat.card G.ConnectedComponent ∧
    betti (graphComplex G) 1 = Module.finrank (ZMod 2) (cycles (graphComplex G) 1) := by
  classical
  let _ := Fintype.ofFinite G.ConnectedComponent
  have hr := LinearMap.finrank_range_add_finrank_ker (incidence G).transpose.mulVecLin
  change (incidence G).transpose.rank + _ = _ at hr
  have hinj := LinearMap.funLeft_injective_of_surjective (ZMod 2) (ZMod 2) G.connectedComponentMk
    (fun c => c.ind fun v => ⟨v, rfl⟩)
  rw [Matrix.rank_transpose, incidence_rank, incidence_ker, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hr
  obtain ⟨hz, ho, _⟩ := Domains.Biology.Neuroscience.BettiMonotonicity.graph_ranks G
  rw [Nat.card_eq_fintype_card]
  exact ⟨by omega, ho⟩

private theorem network_mem {V : Type*} {w : Sym2 V → ℝ} {ε : ℝ} {e : Sym2 V} :
    e ∈ (binaryNetwork w ε).edgeSet ↔ ¬e.IsDiag ∧ ε < w e := by
  rw [binaryNetwork, SimpleGraph.edgeSet_fromEdgeSet]
  exact and_comm

private theorem network_antitone {V : Type*} (w : Sym2 V → ℝ) : Antitone (binaryNetwork w) :=
  fun _ _ h => SimpleGraph.fromEdgeSet_mono fun _ he => lt_of_le_of_lt h he

private theorem network_ext {V : Type*} {w : Sym2 V → ℝ} {ε ε' : ℝ}
    (h : ∀ e : Sym2 V, ¬e.IsDiag → (ε < w e ↔ ε' < w e)) :
    binaryNetwork w ε = binaryNetwork w ε' := by
  apply SimpleGraph.edgeSet_inj.mp
  ext e
  rw [network_mem, network_mem]
  exact and_congr_right (h e)

private theorem sorted_levels {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (w : Sym2 V → ℝ)
    (hq : Fintype.card {e : Sym2 V // ¬e.IsDiag} = q)
    (hpos : ∀ e : Sym2 V, ¬e.IsDiag → 0 < w e) (hi : Set.InjOn w {e | ¬e.IsDiag}) :
    ∃ order : Fin q ≃ {e : Sym2 V // ¬e.IsDiag}, ∃ level : Fin (q + 1) → ℝ,
      level 0 = 0 ∧ StrictMono level ∧ ∀ k : Fin q, level k.succ = w (order k).val := by
  classical
  let f : {e : Sym2 V // ¬e.IsDiag} → ℝ := fun e => w e.val
  let r := Equiv.ofInjective f (fun a b h => Subtype.ext (hi a.property b.property h))
  let _ := Fintype.ofFinite (Set.range f)
  let s := Fintype.orderIsoFinOfCardEq (Set.range f) ((Fintype.card_congr r).symm.trans hq)
  let order := s.toEquiv.trans r.symm
  have hs (k : Fin q) : (s k).val = w (order k).val :=
    (congrArg Subtype.val (r.apply_symm_apply (s k))).symm
  refine ⟨order, Fin.cons 0 (fun k => (s k).val), Fin.cons_zero .., Fin.strictMono_cons.mpr ⟨?_,
    fun _ _ h => s.strictMono h⟩, fun k => (Fin.cons_succ ..).trans (hs k)⟩
  intro k
  rw [hs]
  exact hpos _ (order k).property

private theorem cover_levels {q : ℕ} {level : Fin (q + 1) → ℝ} (h0 : level 0 = 0)
    {ε : ℝ} (hε : 0 ≤ ε) : level (Fin.last q) ≤ ε ∨
      ∃ k : Fin q, level k.castSucc ≤ ε ∧ ε < level k.succ := by
  by_cases h : level (Fin.last q) ≤ ε
  · exact Or.inl h
  right
  by_contra hn
  have hle (i : Fin (q + 1)) : level i ≤ ε := by
    induction i using Fin.induction with
    | zero => simpa only [h0] using hε
    | succ k ih => exact le_of_not_gt fun hk => hn ⟨k, ih, hk⟩
  exact h (hle _)

private theorem step_delete {V : Type*} {q : ℕ} {w : Sym2 V → ℝ}
    (order : Fin q ≃ {e : Sym2 V // ¬e.IsDiag}) {level : Fin (q + 1) → ℝ}
    (hm : StrictMono level) (hw : ∀ k : Fin q, level k.succ = w (order k).val) (k : Fin q) :
    (order k).val ∈ (binaryNetwork w (level k.castSucc)).edgeSet ∧
    binaryNetwork w (level k.succ) = (binaryNetwork w (level k.castSucc)).deleteEdges
      {(order k).val} := by
  refine ⟨network_mem.mpr ⟨(order k).property, (hm k.castSucc_lt_succ).trans_eq (hw k)⟩, ?_⟩
  apply SimpleGraph.edgeSet_inj.mp
  ext e
  rw [SimpleGraph.edgeSet_deleteEdges]
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, network_mem]
  by_cases he : e.IsDiag
  · simp [he]
  · obtain ⟨j, hj⟩ := order.surjective ⟨e, he⟩
    have hje := congrArg Subtype.val hj
    change (order j).val = e at hje
    subst e
    have eq_index : (order j).val = (order k).val ↔ j = k :=
      Subtype.ext_iff.symm.trans order.injective.eq_iff
    simp only [(order j).property, not_false_eq_true, true_and, ← hw, hm.lt_iff_lt, eq_index,
      Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega

private theorem below_last {V : Type*} {q : ℕ} {w : Sym2 V → ℝ}
    (order : Fin q ≃ {e : Sym2 V // ¬e.IsDiag}) {level : Fin (q + 1) → ℝ}
    (hm : StrictMono level) (hw : ∀ k : Fin q, level k.succ = w (order k).val)
    {ε : ℝ} (hε : level (Fin.last q) ≤ ε) : binaryNetwork w ε = ⊥ := by
  apply SimpleGraph.edgeSet_eq_empty.mp
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨hd, hlt⟩ := network_mem.mp he
  obtain ⟨j, hj⟩ := order.surjective ⟨e, hd⟩
  have hjw := (hw j).trans (congrArg (fun z => w z.val) hj)
  exact (not_lt_of_ge ((hm.monotone (Fin.le_last j.succ)).trans hε)) (hjw ▸ hlt)

private theorem interval_network {V : Type*} {q : ℕ} {w : Sym2 V → ℝ}
    (order : Fin q ≃ {e : Sym2 V // ¬e.IsDiag}) {level : Fin (q + 1) → ℝ}
    (hm : StrictMono level) (hw : ∀ k : Fin q, level k.succ = w (order k).val)
    (k : Fin q) (ε : ℝ) (hl : level k.castSucc ≤ ε) (hu : ε < level k.succ) :
    binaryNetwork w ε = binaryNetwork w (level k.castSucc) := by
  apply network_ext
  intro e he
  obtain ⟨j, hj⟩ := order.surjective ⟨e, he⟩
  rw [← (hw j).trans (congrArg (fun z => w z.val) hj)]
  refine ⟨fun h => hl.trans_lt h, fun h => hu.trans_le (hm.monotone ?_)⟩
  have hkj := hm.lt_iff_lt.mp h
  simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hkj ⊢
  omega

private theorem right_continuous_step {q : ℕ} {level : Fin (q + 1) → ℝ} (h0 : level 0 = 0)
    {b : ℝ → ℕ} (hint : ∀ k : Fin q, ∀ ε, level k.castSucc ≤ ε → ε < level k.succ →
      b ε = b (level k.castSucc))
    (hlast : ∀ ε, level (Fin.last q) ≤ ε → b ε = b (level (Fin.last q)))
    (ε : ℝ) (hε : 0 ≤ ε) : ContinuousWithinAt b (Set.Ici ε) ε := by
  rcases cover_levels h0 hε with ht | ⟨k, hlo, hhi⟩
  · apply continuousWithinAt_const.congr (f := fun _ => b (level (Fin.last q)))
    · exact fun x hx => hlast x (ht.trans hx)
    · exact hlast ε ht
  · apply continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => b (level k.castSucc))
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hhi)] with x hx hx'
      exact hint k x (hlo.trans hx) hx'
    · exact hint k ε hlo hhi

/-- **Graph filtration and Betti curves of a weighted complete graph.** On a finite nonempty
vertex type, positive weights on unordered pairs of distinct vertices give the complete graph
at zero and decreasing binary networks under the strict rule `w > ε`. The graph complex has
only vertices and edges; its zeroth Betti number counts connected components and its first
Betti number is the dimension of the cycle space over `ZMod 2`.

If the unordered-edge weights are distinct, the `q = p(p - 1)/2` weights, together with zero,
form `q + 1` increasing levels. Each step deletes exactly its corresponding edge. The last
network is edgeless, and every threshold network is constant on the indicated half-open
intervals or the terminal ray. The degree-zero and degree-one Betti curves are right-continuous,
constant on these same intervals, and determined by their values at the levels. For `p = 1`,
there are no positive-weight levels and every network is the single vertex.

Source: M. K. Chung, H. Lee, A. DiChristofano, H. Ombao and V. Solo,
“Exact topological inference of the resting-state brain networks in twins”,
Network Neuroscience 3(3) (2019), 674–694, sections “Graph filtration” and “Betti numbers”,
Definition 1, Eq. (2), and the proof and following paragraph of Theorem 1.
https://doi.org/10.1162/netn_a_00091 -/
public theorem graph_filtration_and_betti_curves {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] (w : Sym2 V → ℝ)
    (hpositive : ∀ e : Sym2 V, ¬e.IsDiag → 0 < w e) :
    let p := Fintype.card V
    let q := p * (p - 1) / 2
    1 ≤ p ∧
    Nat.card {e : Sym2 V // ¬e.IsDiag} = q ∧
    (∀ ε : ℝ, ∀ x y : V,
      (binaryNetwork w ε).Adj x y ↔ x ≠ y ∧ ε < w s(x, y)) ∧
    binaryNetwork w 0 = ⊤ ∧
    (∀ ε ε' : ℝ, 0 ≤ ε → ε ≤ ε' → binaryNetwork w ε' ≤ binaryNetwork w ε) ∧
    (∀ G : SimpleGraph V,
      betti (graphComplex G) 0 = Nat.card G.ConnectedComponent ∧
      betti (graphComplex G) 1 = Module.finrank (ZMod 2) (cycles (graphComplex G) 1)) ∧
    (p = 1 → q = 0 ∧ ∀ ε : ℝ, 0 ≤ ε → binaryNetwork w ε = ⊥) ∧
    (Set.InjOn w {e : Sym2 V | ¬e.IsDiag} →
      ∃ order : Fin q ≃ {e : Sym2 V // ¬e.IsDiag},
      ∃ level : Fin (q + 1) → ℝ,
        level 0 = 0 ∧ StrictMono level ∧
        (∀ k : Fin q, level k.succ = w (order k).val) ∧
        Antitone (fun k => binaryNetwork w (level k)) ∧
        (∀ k : Fin q,
          (order k).val ∈ (binaryNetwork w (level k.castSucc)).edgeSet ∧
          binaryNetwork w (level k.succ) =
            (binaryNetwork w (level k.castSucc)).deleteEdges {(order k).val}) ∧
        binaryNetwork w (level (Fin.last q)) = ⊥ ∧
        (∀ k : Fin q, ∀ ε : ℝ, level k.castSucc ≤ ε → ε < level k.succ →
          binaryNetwork w ε = binaryNetwork w (level k.castSucc)) ∧
        (∀ ε : ℝ, level (Fin.last q) ≤ ε →
          binaryNetwork w ε = binaryNetwork w (level (Fin.last q))) ∧
        (∀ ε : ℝ, 0 ≤ ε → ∃ k : Fin (q + 1),
          binaryNetwork w ε = binaryNetwork w (level k)) ∧
        (∀ d : ℕ, d ≤ 1 →
          (∀ k : Fin q, ∀ ε : ℝ, level k.castSucc ≤ ε → ε < level k.succ →
            bettiCurve w d ε = bettiCurve w d (level k.castSucc)) ∧
          (∀ ε : ℝ, level (Fin.last q) ≤ ε →
            bettiCurve w d ε = bettiCurve w d (level (Fin.last q))) ∧
          (∀ ε : ℝ, 0 ≤ ε →
            ContinuousWithinAt (bettiCurve w d) (Set.Ici ε) ε) ∧
          (∀ f : ℝ → ℕ,
            (∀ k : Fin q, ∀ ε : ℝ, level k.castSucc ≤ ε → ε < level k.succ →
              f ε = f (level k.castSucc)) →
            (∀ ε : ℝ, level (Fin.last q) ≤ ε → f ε = f (level (Fin.last q))) →
            (∀ k : Fin (q + 1), f (level k) = bettiCurve w d (level k)) →
            ∀ ε : ℝ, 0 ≤ ε → f ε = bettiCurve w d ε))) := by
  classical
  dsimp only
  let q := Fintype.card V * (Fintype.card V - 1) / 2
  have hcard : Fintype.card {e : Sym2 V // ¬e.IsDiag} = q :=
    (Sym2.card_subtype_not_diag (α := V)).trans (Nat.choose_two_right _)
  refine ⟨Fintype.card_pos, (Nat.card_eq_fintype_card).trans hcard, ?_, ?_,
    fun _ _ _ h => network_antitone w h, graph_betti, ?_, ?_⟩
  · intro ε x y
    rw [binaryNetwork, SimpleGraph.fromEdgeSet_adj]
    exact and_comm
  · apply SimpleGraph.edgeSet_inj.mp
    ext e
    rw [network_mem, SimpleGraph.edgeSet_top]
    exact ⟨And.left, fun h => ⟨h, hpositive e h⟩⟩
  · intro hp
    refine ⟨by simp [hp], fun ε _ => ?_⟩
    let _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hp.le
    exact Subsingleton.elim _ _
  · intro hi
    obtain ⟨order, level, h0, hm, hw⟩ := sorted_levels w hcard hpositive hi
    have last (ε : ℝ) (h : level (Fin.last q) ≤ ε) := below_last order hm hw h
    have ray (ε : ℝ) (h : level (Fin.last q) ≤ ε) := (last ε h).trans (last _ le_rfl).symm
    have interval := interval_network order hm hw
    refine ⟨order, level, h0, hm, hw, (network_antitone w).comp_monotone hm.monotone,
      step_delete order hm hw, last _ le_rfl, interval, ray, ?_, ?_⟩
    · intro ε hε
      rcases cover_levels h0 hε with ht | ⟨k, hl, hu⟩
      · exact ⟨Fin.last q, ray ε ht⟩
      · exact ⟨k.castSucc, interval k ε hl hu⟩
    · intro d _
      have intB (k : Fin q) (ε : ℝ) (hl : level k.castSucc ≤ ε) (hu : ε < level k.succ) :=
        congrArg (fun G => betti (graphComplex G) d) (interval k ε hl hu)
      have rayB (ε : ℝ) (h : level (Fin.last q) ≤ ε) :=
        congrArg (fun G => betti (graphComplex G) d) (ray ε h)
      refine ⟨intB, rayB, right_continuous_step (b := bettiCurve w d) h0 intB rayB, ?_⟩
      intro f fint fray flevel ε hε
      rcases cover_levels h0 hε with ht | ⟨k, hl, hu⟩
      · exact (fray ε ht).trans ((flevel _).trans (rayB ε ht).symm)
      · exact (fint k ε hl hu).trans ((flevel _).trans (intB k ε hl hu).symm)

end WantedExt.Biology.GraphFiltrationWanted
