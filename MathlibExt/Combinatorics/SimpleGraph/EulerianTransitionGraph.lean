/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EulerianTurningCost
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum

/-!
# The graph of chosen transitions of a multigraph

Keep all incidences between a half-edge and the middle edge of its original edge in the
line graph of the twice-subdivided multigraph. Between two half-edges retain only the turns
selected by the transition system at their common vertex. This graph distinguishes a single
Eulerian circuit from several disjoint circuits following locally admissible turns.

## References

[Ellis-Monaghan et al., *DNA origami and the complexity of Eulerian circuits with turning costs*
(§§2, 4)][ellisMonaghan2013turningCosts].
-/

@[expose] public section

namespace SimpleGraph.EdgeIndexedMultigraph

variable {V E : Type*} (M : EdgeIndexedMultigraph V E)

/-- **Edge-transition graph of a local transition system.**
The transition graph keeps the half-edge incidences of the subdivided line graph and only
selected turns between half-edges. Its vertices represent original edges and half-edges.

Source: introduced here. -/
def transitionGraph [DecidableEq V] (T : V → Finset (Sym2 E)) :
    SimpleGraph (M.HalfEdge ⊕ E) where
  Adj a b := M.subdivideTwice.lineGraph.Adj a b ∧
    match a, b with
    | .inl x, .inl y => s(x.1.2, y.1.2) ∈ T x.1.1
    | _, _ => True
  symm := by
    constructor
    intro a b h
    refine ⟨h.1.symm, ?_⟩
    rcases a with x | e <;> rcases b with y | f
    · have hv := (M.lineGraph_subdivideTwice_adj_inl_inl.mp h.1).2
      change s(y.1.2, x.1.2) ∈ T y.1.1
      rw [← hv, Sym2.eq_swap]
      exact h.2
    all_goals trivial
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/- The transition graph is a spanning subgraph of the twice-subdivided line graph. -/
theorem transitionGraph_le [DecidableEq V] (T : V → Finset (Sym2 E)) :
    M.transitionGraph T ≤ M.subdivideTwice.lineGraph := fun _ _ h => h.1

@[simp]
theorem transitionGraph_adj_inl_inl [DecidableEq V] (T : V → Finset (Sym2 E))
    {x y : M.HalfEdge} : (M.transitionGraph T).Adj (.inl x) (.inl y) ↔
      (x ≠ y ∧ x.1.1 = y.1.1) ∧ s(x.1.2, y.1.2) ∈ T x.1.1 := by
  change (M.subdivideTwice.lineGraph.Adj (.inl x) (.inl y) ∧ _) ↔ _
  rw [M.lineGraph_subdivideTwice_adj_inl_inl]

@[simp]
theorem transitionGraph_adj_inl_inr [DecidableEq V] (T : V → Finset (Sym2 E))
    {x : M.HalfEdge} {e : E} : (M.transitionGraph T).Adj (.inl x) (.inr e) ↔ x.1.2 = e := by
  change (M.subdivideTwice.lineGraph.Adj (.inl x) (.inr e) ∧ True) ↔ _
  rw [and_true, M.lineGraph_subdivideTwice_adj_inl_inr]

@[simp]
theorem transitionGraph_adj_inr_inl [DecidableEq V] (T : V → Finset (Sym2 E))
    {x : M.HalfEdge} {e : E} : (M.transitionGraph T).Adj (.inr e) (.inl x) ↔ x.1.2 = e := by
  rw [(M.transitionGraph T).adj_comm, M.transitionGraph_adj_inl_inr]

@[simp]
theorem not_transitionGraph_adj_inr_inr [DecidableEq V] (T : V → Finset (Sym2 E))
    {e f : E} : ¬ (M.transitionGraph T).Adj (.inr e) (.inr f) :=
  fun h => M.not_lineGraph_subdivideTwice_adj_inr_inr h.1

/- When all selected turns have zero cost, every edge of their transition graph has zero
weight in the subdivided line graph. -/
theorem lineWeight_eq_zero_of_transitionGraph_adj [DecidableEq V] (T : V → Finset (Sym2 E))
    (weight : TurningCosts V E) (hzero : ∀ v s, s ∈ T v → weight v s = 0)
    {a b : M.HalfEdge ⊕ E} (h : (M.transitionGraph T).Adj a b) :
    M.lineWeight weight s(a, b) = 0 := by
  rcases a with x | e <;> rcases b with y | f
  · obtain ⟨⟨-, hv⟩, hs⟩ := (M.transitionGraph_adj_inl_inl T).mp h
    rw [M.lineWeight_inl_inl, ite_eq_left hv]
    exact hzero _ _ hs
  · exact M.lineWeight_inl_inr _ _ _
  · exact M.lineWeight_inr_inl _ _ _
  · exact (M.not_transitionGraph_adj_inr_inr T h).elim

/- For a family of transition systems, each vertex of the transition graph has exactly two
neighbors: a half-edge is incident with its local mate and its middle edge, and a middle edge
is incident with the two half-edges of the original edge. -/
theorem transitionGraph_ncard_neighborSet [DecidableEq V] (T : V → Finset (Sym2 E))
    (hT : ∀ v, M.IsTransitionSystem v (T v)) (a : M.HalfEdge ⊕ E) :
    ((M.transitionGraph T).neighborSet a).ncard = 2 := by
  rcases a with x | e
  · let i : {e // M.Inc x.1.1 e} := ⟨x.1.2, x.prop⟩
    obtain ⟨mate, -, hm⟩ := exists_transitionMate (hT x.1.1)
    let y : M.HalfEdge := ⟨(x.1.1, (mate i).val), (mate i).prop⟩
    have hxy : x ≠ y := fun h => (hm i).1
      (Subtype.ext (congrArg (fun a : M.HalfEdge => a.1.2) h).symm)
    have hset : (M.transitionGraph T).neighborSet (.inl x) = {Sum.inl y, Sum.inr x.1.2} := by
      ext b
      rcases b with z | f
      · rw [mem_neighborSet, M.transitionGraph_adj_inl_inl]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, Sum.inl_ne_inr,
          or_false]
        constructor
        · rintro ⟨⟨hxz, hv⟩, hp⟩
          obtain ⟨s, -, hs⟩ := (hT x.1.1).2 x.1.2 x.prop
          have hpair := (hs _ ⟨hp, Sym2.mem_mk_left _ _⟩).trans
            (hs _ ⟨(hm i).2, Sym2.mem_mk_left _ _⟩).symm
          rcases Sym2.eq_iff.mp hpair with ⟨-, h⟩ | ⟨-, h⟩
          · exact Subtype.ext (Prod.ext hv.symm h)
          · exact (hxz (Subtype.ext (Prod.ext hv h.symm))).elim
        · rintro rfl
          exact ⟨⟨hxy, rfl⟩, (hm i).2⟩
      · simp [mem_neighborSet, eq_comm]
    rw [hset, Set.ncard_pair Sum.inl_ne_inr]
  · obtain ⟨⟨u, v⟩, hends⟩ := Sym2.mk_surjective (M.ends e)
    have he : M.ends e = s(u, v) := hends.symm
    have huv : u ≠ v := by
      rintro rfl
      exact M.loopless e u he
    let x : M.HalfEdge := ⟨(u, e), (M.inc_iff u e).mpr (he.symm ▸ Sym2.mem_mk_left u v)⟩
    let y : M.HalfEdge := ⟨(v, e), (M.inc_iff v e).mpr (he.symm ▸ Sym2.mem_mk_right u v)⟩
    have hset : (M.transitionGraph T).neighborSet (.inr e) = {Sum.inl x, Sum.inl y} := by
      ext a
      rcases a with z | f
      · rw [mem_neighborSet, M.transitionGraph_adj_inr_inl]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq]
        constructor
        · intro hz
          have h := (M.inc_iff _ _).mp z.prop
          rw [hz, he, Sym2.mem_iff] at h
          exact h.imp (fun h => Subtype.ext (Prod.ext h hz))
            (fun h => Subtype.ext (Prod.ext h hz))
        · rintro (rfl | rfl) <;> rfl
      · simp [mem_neighborSet, M.not_transitionGraph_adj_inr_inr]
    rw [hset, Set.ncard_pair]
    intro h
    exact huv (congrArg (fun a : M.HalfEdge => a.1.1) (Sum.inl.inj h))

/- A finite connected transition graph for zero-cost local pairings gives a zero-cost Eulerian
circuit in the original multigraph. The connected transition graph is a single cycle and hence
supplies a Hamiltonian cycle of the full subdivided line graph. -/
theorem exists_zeroCostCircuit_of_connected_transitionGraph [Finite V] [Finite E]
    [DecidableEq V] (T : V → Finset (Sym2 E))
    (hT : ∀ v, M.IsTransitionSystem v (T v)) (w : TurningCosts V E)
    (hzero : ∀ v s, s ∈ T v → w v s = 0) (hc : (M.transitionGraph T).Connected) :
    ∃ (u : V) (p : M.IndexedWalk u u), p.IsEulerian ∧ p.turningCost w = 0 := by
  classical
  let G := M.transitionGraph T
  have hcycles : G.IsCycles := fun {v} _ => M.transitionGraph_ncard_neighborSet T hT v
  obtain ⟨a⟩ := hc.nonempty
  have hne : (G.neighborSet a).Nonempty := Set.nonempty_of_ncard_ne_zero (by
    change ((M.transitionGraph T).neighborSet a).ncard ≠ 0
    rw [M.transitionGraph_ncard_neighborSet T hT]
    decide)
  have ha : a ∈ (G.connectedComponentMk a).supp := rfl
  obtain ⟨q, hq, hv⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp ha hne
  have hle : G ≤ M.subdivideTwice.lineGraph := M.transitionGraph_le T
  have hH : (q.mapLe hle).IsHamiltonianCycle := by
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
    refine ⟨hq.mapLe hle, fun b => ?_⟩
    rw [Walk.support_mapLe_eq_support, ← q.mem_verts_toSubgraph, hv,
      ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.eq.mpr (hc b a)
  have hcost {b c : M.HalfEdge ⊕ E} (r : G.Walk b c) :
      M.tourWeight w (r.mapLe hle) = 0 := by
    induction r with
    | nil => rfl
    | @cons b c d h r ih =>
      change M.lineWeight w s(b, c) + M.tourWeight w (r.mapLe hle) = 0
      rw [M.lineWeight_eq_zero_of_transitionGraph_adj T w hzero h, ih, zero_add]
  obtain ⟨u, p, hp, hw⟩ := M.exists_isEulerian_of_isHamiltonianCycle w hH
  exact ⟨u, p, hp, hw.trans (hcost q)⟩

/- The middle edges of a selected pair are connected along the two half-edge incidences and
that pair's local turn. -/
theorem transitionGraph_reachable_of_pair [DecidableEq V] (T : V → Finset (Sym2 E))
    {v : V} (hT : M.IsTransitionSystem v (T v)) {e f : E} (hm : s(e, f) ∈ T v) :
    (M.transitionGraph T).Reachable (.inr e) (.inr f) := by
  obtain ⟨a, b, hab, hne, ha, hb⟩ := hT.1 _ hm
  have hinc (c : E) (hc : c ∈ s(e, f)) : M.Inc v c := by
    rw [hab, Sym2.mem_iff] at hc
    rcases hc with rfl | rfl
    · exact ha
    · exact hb
  have hef : e ≠ f := by
    rintro rfl
    rcases Sym2.eq_iff.mp hab with h | h
    · exact hne (h.1.symm.trans h.2)
    · exact hne (h.2.symm.trans h.1)
  let x : M.HalfEdge := ⟨(v, e), hinc e (Sym2.mem_mk_left _ _)⟩
  let y : M.HalfEdge := ⟨(v, f), hinc f (Sym2.mem_mk_right _ _)⟩
  have hxy : x ≠ y := fun h => hef (congrArg (fun z : M.HalfEdge => z.1.2) h)
  have hx := (M.transitionGraph_adj_inr_inl T (x := x) (e := e)).mpr rfl
  have hy := (M.transitionGraph_adj_inl_inr T (x := y) (e := f)).mpr rfl
  have hturn : (M.transitionGraph T).Adj (.inl x) (.inl y) :=
    (M.transitionGraph_adj_inl_inl T).mpr ⟨⟨hxy, rfl⟩, hm⟩
  exact hx.reachable.trans (hturn.reachable.trans hy.reachable)

/- The transition graph selected by an Eulerian circuit is connected when the multigraph has
at least one edge. Any turn connects the middle edges of the two edges it pairs, and the circuit
visits every edge. -/
theorem transitionGraph_connected_of_isEulerian [Nonempty E] [DecidableEq V] [DecidableEq E]
    {u : V} {p : M.IndexedWalk u u} (hp : p.IsEulerian) :
    (M.transitionGraph p.transitionSystem).Connected := by
  let G := M.transitionGraph p.transitionSystem
  have hstraight (a : M.HalfEdge) : G.Reachable (.inl a) (.inr a.1.2) :=
    ((M.transitionGraph_adj_inl_inr p.transitionSystem).mpr rfl).reachable
  have hre (e f : E) : G.Reachable (.inr e) (.inr f) := by
    apply ConnectedComponent.exact
    refine edgeLabel_eq_of_transitionSystem hp (fun e => G.connectedComponentMk (.inr e)) ?_ e f
    intro v i j hpair
    exact ConnectedComponent.eq.mpr (M.transitionGraph_reachable_of_pair p.transitionSystem
      (isTransitionSystem_transitionSystem hp v) hpair)
  obtain ⟨e⟩ := ‹Nonempty E›
  apply (connected_iff_exists_forall_reachable (M.transitionGraph p.transitionSystem)).mpr
  refine ⟨.inr e, ?_⟩
  rintro (a | f)
  · exact (hre e a.1.2).trans (hstraight a).symm
  · exact hre e f

/-- **A connected zero-cost transition system gives an Eulerian circuit.**
A finite multigraph with at least one edge has a zero-cost Eulerian circuit exactly when it
has a zero-cost transition system at every vertex whose transition graph is connected.

Source: derived here. -/
theorem exists_zeroCostCircuit_iff_connected_transitionGraph [Finite V] [Finite E] [Nonempty E]
    [DecidableEq V] (w : TurningCosts V E) :
    (∃ (u : V) (p : M.IndexedWalk u u), p.IsEulerian ∧ p.turningCost w = 0) ↔
      ∃ T : V → Finset (Sym2 E), (∀ v, M.IsTransitionSystem v (T v)) ∧
        (∀ v s, s ∈ T v → w v s = 0) ∧ (M.transitionGraph T).Connected := by
  classical
  constructor
  · rintro ⟨u, p, hp, hw⟩
    exact ⟨p.transitionSystem, isTransitionSystem_transitionSystem hp,
      (turningCost_eq_zero_iff_transitionSystem w hp).mp hw,
      M.transitionGraph_connected_of_isEulerian hp⟩
  · rintro ⟨T, hT, hz, hc⟩
    exact M.exists_zeroCostCircuit_of_connected_transitionGraph T hT w hz hc

/-- **Involutive port matchings define a transition system.**
A fixed-point-free involution on the incident ports gives a transition system. Each of its
unordered pairs occurs once in the image finset, even though it has two incident endpoints.

Source: derived here. -/
theorem isTransitionSystem_of_involutive_ports {ι : Type*} [Fintype ι] [DecidableEq E]
    {v : V} (ports : ι ≃ {e // M.Inc v e}) (mate : ι → ι)
    (hinv : Function.Involutive mate) (hne : ∀ i, mate i ≠ i) :
    M.IsTransitionSystem v (Finset.univ.image fun i => s((ports i).val, (ports (mate i)).val)) := by
  let pair (i : ι) := s((ports i).val, (ports (mate i)).val)
  have hports : Function.Injective (fun i => (ports i).val) :=
    Subtype.val_injective.comp ports.injective
  change M.IsTransitionSystem v (Finset.univ.image pair)
  constructor
  · intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨_, _, rfl, fun h => hne i (hports h).symm, (ports i).prop, (ports (mate i)).prop⟩
  · intro e he
    let i := ports.symm ⟨e, he⟩
    have hi : (ports i).val = e := congrArg Subtype.val (ports.apply_symm_apply ⟨e, he⟩)
    refine ⟨pair i, ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · change e ∈ s((ports i).val, (ports (mate i)).val)
      rw [hi]
      exact Sym2.mem_mk_left _ _
    · intro t ⟨ht, hm⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht
      change e ∈ s((ports j).val, (ports (mate j)).val) at hm
      rcases Sym2.mem_iff.mp hm with h | h
      · have hij := hports (hi.trans h)
        rw [hij]
      · have hij := hports (hi.trans h)
        rw [hij]
        change s((ports j).val, (ports (mate j)).val) =
          s((ports (mate j)).val, (ports (mate (mate j))).val)
        rw [hinv]
        exact Sym2.eq_swap

/- A transition system at a vertex of degree two must pair its two incident edges. -/
theorem mem_transitionSystem_of_degree_two [Finite E] {v : V} {T : Finset (Sym2 E)}
    (hT : M.IsTransitionSystem v T) (hd : M.degree v = 2) {e f : E}
    (he : M.Inc v e) (hf : M.Inc v f) (hne : e ≠ f) : s(e, f) ∈ T := by
  have hsubset : ({e, f} : Set E) ⊆ {g | M.Inc v g} := by
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact he
    · obtain rfl := Set.mem_singleton_iff.mp hg
      exact hf
  have hset := Set.eq_of_subset_of_ncard_le hsubset
    (by rw [← degree_eq_ncard_inc, hd, Set.ncard_pair hne])
  let ei : {g // M.Inc v g} := ⟨e, he⟩
  obtain ⟨mate, -, hm⟩ := exists_transitionMate hT
  have hmem : (mate ei).val ∈ {g | M.Inc v g} := (mate ei).prop
  rw [← hset, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h
  · exact False.elim ((hm ei).1 (Subtype.ext h))
  · have ht := (hm ei).2
    change s(e, (mate ei).val) ∈ T at ht
    rwa [h] at ht

/- A nonempty proper set of edges cannot contain the selected mate at every incidence of each
of its edges in an Eulerian circuit. Otherwise membership in the set would be preserved through
every turn, although the circuit uses both an edge in the set and an edge outside it. -/
theorem false_of_eulerian_closed_edge_set [DecidableEq V] [DecidableEq E] {u : V}
    {p : M.IndexedWalk u u} (hp : p.IsEulerian) (S : Set E) {e f : E}
    (he : e ∈ S) (hf : f ∉ S)
    (hclosed : ∀ v a, M.Inc v a → a ∈ S →
      ∃ b ∈ S, s(a, b) ∈ p.transitionSystem v) : False := by
  have hforward (v : V) (a b : E) (hab : s(a, b) ∈ p.transitionSystem v) (ha : a ∈ S) :
      b ∈ S := by
    have hsys := isTransitionSystem_transitionSystem hp v
    have hinc : M.Inc v a := by
      obtain ⟨c, d, hcd, -, hc, hd⟩ := hsys.1 _ hab
      rcases Sym2.eq_iff.mp hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc
      · exact hd
    obtain ⟨c, hc, hpair⟩ := hclosed v a hinc ha
    obtain ⟨t, -, hu⟩ := hsys.2 a hinc
    have hab' := hu _ ⟨hab, Sym2.mem_mk_left _ _⟩
    have hac' := hu _ ⟨hpair, Sym2.mem_mk_left _ _⟩
    rcases Sym2.eq_iff.mp (hab'.trans hac'.symm) with ⟨-, h⟩ | ⟨-, h⟩
    · exact h.symm ▸ hc
    · exact h.symm ▸ ha
  have hlabel (v : V) (a b : E) (hab : s(a, b) ∈ p.transitionSystem v) :
      (a ∈ S) = (b ∈ S) := by
    apply propext
    have hba : s(b, a) ∈ p.transitionSystem v := by rwa [Sym2.eq_swap]
    exact ⟨hforward v a b hab, hforward v b a hba⟩
  exact hf (Eq.mp (edgeLabel_eq_of_transitionSystem hp (fun a => a ∈ S) hlabel e f) he)

/- The graph on original edge identities whose adjacencies are selected turns. It is the
transition graph with each incidence to a middle edge contracted. -/
def transitionPairGraph (T : V → Finset (Sym2 E)) : SimpleGraph E where
  Adj e f := e ≠ f ∧ ∃ v, s(e, f) ∈ T v
  symm := ⟨by
    rintro e f ⟨hne, v, h⟩
    refine ⟨hne.symm, v, ?_⟩
    rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/- Passing between edge identities through prescribed turns gives the same reachability as
walking between their middle-edge vertices in the transition graph. -/
theorem transitionGraph_reachable_inr_iff [DecidableEq V] (T : V → Finset (Sym2 E))
    (hT : ∀ v, M.IsTransitionSystem v (T v)) (e f : E) :
    (M.transitionGraph T).Reachable (.inr e) (.inr f) ↔
      (transitionPairGraph T).Reachable e f := by
  let G := M.transitionGraph T
  let H := transitionPairGraph T
  let edge : M.HalfEdge ⊕ E → E := Sum.elim (fun x => x.1.2) id
  have project {a b : M.HalfEdge ⊕ E} (h : G.Adj a b) : H.Reachable (edge a) (edge b) := by
    rcases a with x | i <;> rcases b with y | j
    · obtain ⟨⟨hne, hv⟩, hp⟩ := (M.transitionGraph_adj_inl_inl T).mp h
      have he : x.1.2 ≠ y.1.2 := fun he => hne (Subtype.ext (Prod.ext hv he))
      exact (show H.Adj (edge (.inl x)) (edge (.inl y)) from ⟨he, x.1.1, hp⟩).reachable
    · have he := (M.transitionGraph_adj_inl_inr T).mp h
      change H.Reachable x.1.2 j
      rw [he]
    · have he := (M.transitionGraph_adj_inr_inl T).mp h
      change H.Reachable i y.1.2
      rw [he]
    · exact (M.not_transitionGraph_adj_inr_inr T h).elim
  have project_walk {a b : M.HalfEdge ⊕ E} (r : G.Walk a b) :
      H.Reachable (edge a) (edge b) := by
    induction r with
    | nil => exact ⟨.nil⟩
    | cons h _ ih => exact (project h).trans ih
  have lift_walk {i j : E} (r : H.Walk i j) : G.Reachable (.inr i) (.inr j) := by
    induction r with
    | nil => exact ⟨.nil⟩
    | @cons a b c h _ ih =>
      obtain ⟨-, v, hp⟩ : a ≠ b ∧ ∃ v, s(a, b) ∈ T v := h
      exact (M.transitionGraph_reachable_of_pair T (hT v) hp).trans ih
  exact ⟨fun ⟨r⟩ => project_walk r, fun ⟨r⟩ => lift_walk r⟩

/-- **Connectivity of the transition graph is equivalent to connectivity of the pairing graph.**
For genuine transition systems on a multigraph with edges, the graph on edge identities is
connected exactly when the full transition graph is connected.

Source: derived here. -/
theorem transitionGraph_connected_iff_pairGraph [DecidableEq V] [Nonempty E]
    (T : V → Finset (Sym2 E)) (hT : ∀ v, M.IsTransitionSystem v (T v)) :
    (M.transitionGraph T).Connected ↔ (transitionPairGraph T).Connected := by
  obtain ⟨e⟩ := ‹Nonempty E›
  constructor
  · intro h
    apply ((transitionPairGraph T).connected_iff_exists_forall_reachable).mpr
    exact ⟨e, fun f => (M.transitionGraph_reachable_inr_iff T hT e f).mp (h _ _)⟩
  · intro h
    apply ((M.transitionGraph T).connected_iff_exists_forall_reachable).mpr
    have hre (f : E) := (M.transitionGraph_reachable_inr_iff T hT e f).mpr (h e f)
    refine ⟨.inr e, ?_⟩
    rintro (a | f)
    · exact (hre a.1.2).trans ((M.transitionGraph_adj_inr_inl T).mpr rfl).reachable
    · exact hre f

end SimpleGraph.EdgeIndexedMultigraph
