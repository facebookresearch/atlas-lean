/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostReadAssignment
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSwitchTurns
import Mathlib.Data.Fintype.EquivFin

/-!
# Prescribing the local turns of the reduction graph

Choose one alternating matching at each variable ring and one switch setting at each apex
layer. Every other vertex has degree two, so the turn there is forced. This defines a local
transition system everywhere and all its turns have cost zero. Connectedness is separate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

variable {n : ℕ} (φ : TriangleFormula n)

/-- A wire segment as an edge of the full graph. -/
def wireEdge (e : φ.apexNetwork.Edge) : φ.ReductionEdge := .inr (.inr (.inl e))

/-- The injection of wire segments into the full edge type. -/
theorem wireEdge_injective : Function.Injective φ.wireEdge := fun _ _ h =>
  Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))

/-- Wire incidence is unchanged by embedding the network in the full graph. -/
theorem wireEdge_inc (v : φ.apexNetwork.Vertex) (e : φ.apexNetwork.Edge) :
    φ.reductionGraph.Inc (.inr v) (φ.wireEdge e) ↔ φ.apexNetwork.graph.Inc v e := by
  change (φ.apexNetwork.graph.extendVertices φ.reductionApexEmbedding).Inc
    (φ.reductionApexEmbedding v) e ↔ _
  rw [extendVertices_inc_apply]

private theorem transitionSystem_image {V E V' E' : Type*}
    {M : EdgeIndexedMultigraph V E} {M' : EdgeIndexedMultigraph V' E'} {v : V} {v' : V'}
    {f : E' → E} (hinj : Function.Injective f) (hinc : ∀ e, M'.Inc v' e → M.Inc v (f e))
    (honto : ∀ e, M.Inc v e → ∃ g, M'.Inc v' g ∧ f g = e)
    [DecidableEq E] {P : Finset (Sym2 E')} (hP : M'.IsTransitionSystem v' P) :
    M.IsTransitionSystem v (P.image (Sym2.map f)) := by
  constructor
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨e, g, rfl, hne, he, hg⟩ := hP.1 s hs
    exact ⟨_, _, rfl, fun h => hne (hinj h), hinc _ he, hinc _ hg⟩
  · intro e he
    obtain ⟨g, hg, rfl⟩ := honto e he
    obtain ⟨s, ⟨hs, hm⟩, hu⟩ := hP.2 g hg
    refine ⟨Sym2.map f s, ⟨Finset.mem_image.mpr ⟨s, hs, rfl⟩,
      Sym2.mem_map.mpr ⟨g, hm, rfl⟩⟩, ?_⟩
    intro t ⟨ht, htmem⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨b, hb, hbg⟩ := Sym2.mem_map.mp htmem
    exact congrArg (Sym2.map f) (hu r ⟨hr, hinj hbg ▸ hb⟩)

private theorem exists_transitionSystem_degree_two {V E : Type*}
    (M : EdgeIndexedMultigraph V E) [Finite E] {v : V} (hd : M.degree v = 2) :
    ∃ T, M.IsTransitionSystem v T := by
  classical
  let : Fintype {e // M.Inc v e} := Fintype.ofFinite _
  have hcard : Fintype.card {e // M.Inc v e} = 2 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card ({e | M.Inc v e} : Set E) = 2
    rw [Nat.card_coe_set_eq, ← degree_eq_ncard_inc, hd]
  let port := (Fintype.equivFinOfCardEq hcard).symm
  have hne : ∀ k : Fin 2, k.rev ≠ k := by decide
  exact ⟨_, M.isTransitionSystem_of_involutive_ports port Fin.rev Fin.rev_rev hne⟩

/-- The selected pair at a junction, indexed by one of its incident ports. -/
noncomputable def selectedJunctionPair (state : φ.UsedVariable → Bool) (v : φ.UsedVariable)
    (k : Fin (φ.ringSize v)) (p : Fin 8) : Sym2 φ.ReductionEdge :=
  s((φ.junctionPorts v k p).val, (φ.junctionPorts v k (junctionMate (state v) p)).val)

/-- The selected turn at a layer, as a pair of edges of the whole graph. -/
def selectedWirePair (active : Fin φ.apexNetwork.schedule.length → Bool)
    (k : Fin φ.apexNetwork.schedule.length) (w : Fin φ.apexPorts.length) :
    Sym2 φ.ReductionEdge :=
  Sym2.map φ.wireEdge (φ.apexNetwork.selectedLayerPair k (active k) w)

private theorem exists_selectedLayer (active : Fin φ.apexNetwork.schedule.length → Bool)
    (l : φ.apexNetwork.LayerVertex) :
    ∃ T : Finset (Sym2 φ.ReductionEdge),
      φ.reductionGraph.IsTransitionSystem (.inr (.inr (.inl l))) T ∧
      ∀ w, φ.apexNetwork.layer l.val.1 w = .inr (.inl l) →
        φ.selectedWirePair active l.val.1 w ∈ T := by
  classical
  let N := φ.apexNetwork
  obtain ⟨⟨k, i⟩, hke⟩ := l
  let l : N.LayerVertex := ⟨(k, i), hke⟩
  have hself : N.layer k i = .inr (.inl l) := by
    have hrep : N.representative k i = i := ite_eq_right hke
    apply congrArg (fun l : N.LayerVertex => (Sum.inr (Sum.inl l) : N.Vertex))
    exact Subtype.ext (Prod.ext rfl hrep)
  have hcard : Nat.card {e // N.graph.Inc (.inr (.inl l)) e} =
      Nat.card {e // φ.reductionGraph.Inc (.inr (.inr (.inl l))) e} := by
    change Nat.card ({e | N.graph.Inc (.inr (.inl l)) e} : Set N.Edge) =
      Nat.card ({e | φ.reductionGraph.Inc (.inr (.inr (.inl l))) e} : Set φ.ReductionEdge)
    simp only [Nat.card_coe_set_eq, ← degree_eq_ncard_inc]
    exact (φ.reductionGraph_degree_layer l).symm
  let incWire : {e // N.graph.Inc (.inr (.inl l)) e} →
      {e // φ.reductionGraph.Inc (.inr (.inr (.inl l))) e} :=
    fun e => ⟨φ.wireEdge e.val, (φ.wireEdge_inc _ _).mpr e.prop⟩
  have hsurj : Function.Surjective incWire :=
    ((Nat.bijective_iff_injective_and_card incWire).mpr
      ⟨fun _ _ h => Subtype.ext (φ.wireEdge_injective (congrArg Subtype.val h)), hcard⟩).2
  let T := N.selectedLayerTurns k (active k) i
  refine ⟨T.image (Sym2.map φ.wireEdge), ?_, ?_⟩
  · have hT : N.graph.IsTransitionSystem (.inr (.inl l)) T :=
      hself ▸ N.selectedLayerTurns_isTransitionSystem k (active k) i
    refine transitionSystem_image φ.wireEdge_injective (fun e => (φ.wireEdge_inc _ e).mpr) ?_ hT
    intro e he
    obtain ⟨g, hg⟩ := hsurj ⟨e, he⟩
    exact ⟨g.val, g.prop, congrArg Subtype.val hg⟩
  · intro w hw
    have hrep := (N.layer_eq_iff.mp (hw.trans hself.symm)).2
    exact Finset.mem_image.mpr ⟨N.selectedLayerPair k (active k) w,
      Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep⟩, rfl⟩, rfl⟩

/-- There are zero-cost transition systems realizing all the prescribed junction and switch
turns. At a vertex of degree two their only turn is forced by the incidence. -/
theorem exists_prescribedTurnSystems (state : φ.UsedVariable → Bool)
    (active : Fin φ.apexNetwork.schedule.length → Bool) :
    ∃ T : φ.ReductionVertex → Finset (Sym2 φ.ReductionEdge),
      (∀ v, φ.reductionGraph.IsTransitionSystem v (T v)) ∧
      (∀ v s, s ∈ T v → φ.reductionCosts v s = 0) ∧
      (∀ v k p, φ.selectedJunctionPair state v k p ∈ T (φ.junctionVertex v k)) ∧
      (∀ k w, φ.selectedWirePair active k w ∈ T (.inr (φ.apexNetwork.layer k w))) := by
  classical
  have hlocal (x : φ.ReductionVertex) : ∃ T : Finset (Sym2 φ.ReductionEdge),
      φ.reductionGraph.IsTransitionSystem x T ∧ (∀ s ∈ T, φ.reductionCosts x s = 0) ∧
        match x with
        | .inl ⟨v, .inl k⟩ => ∀ p, φ.selectedJunctionPair state v k p ∈ T
        | .inr (.inr (.inl l)) => ∀ w,
          φ.apexNetwork.layer l.val.1 w = .inr (.inl l) →
            φ.selectedWirePair active l.val.1 w ∈ T
        | _ => True := by
    rcases x with ⟨v, (k | t)⟩ | (w | (l | w))
    · let T := Finset.univ.image (φ.selectedJunctionPair state v k)
      have hn : ∀ (b : Bool) (p : Fin 8), junctionMate b p ≠ p := by decide
      have hsys : φ.reductionGraph.IsTransitionSystem (φ.junctionVertex v k) T :=
        φ.reductionGraph.isTransitionSystem_of_involutive_ports (φ.junctionPorts v k)
          (junctionMate (state v)) (junctionMate_involutive_adjacent (state v)).1 (hn (state v))
      refine ⟨T, hsys, ?_, fun p => Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩
      intro s hs
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hs
      exact (φ.junctionPair_zero_iff v k p _).mpr
        ((junctionMate_involutive_adjacent (state v)).2 p)
    · obtain ⟨T, hT⟩ := exists_transitionSystem_degree_two φ.reductionGraph
        (φ.reductionGraph_degree_variable_terminal v t)
      exact ⟨T, hT, fun _ _ => rfl, trivial⟩
    · obtain ⟨T, hT⟩ := exists_transitionSystem_degree_two φ.reductionGraph
        (φ.reductionGraph_degree_input w)
      exact ⟨T, hT, fun _ _ => rfl, trivial⟩
    · obtain ⟨T, hT, hTurns⟩ := φ.exists_selectedLayer active l
      exact ⟨T, hT, fun _ _ => rfl, hTurns⟩
    · obtain ⟨T, hT⟩ := exists_transitionSystem_degree_two φ.reductionGraph
        (φ.reductionGraph_degree_output w)
      exact ⟨T, hT, fun _ _ => rfl, trivial⟩
  let T (x : φ.ReductionVertex) := Classical.choose (hlocal x)
  have hT (x : φ.ReductionVertex) := Classical.choose_spec (hlocal x)
  refine ⟨T, fun x => (hT x).1, fun x => (hT x).2.1, ?_, ?_⟩
  · exact fun v k p => (hT (φ.junctionVertex v k)).2.2 p
  · intro k w
    exact (hT (.inr (φ.apexNetwork.layer k w))).2.2 w rfl

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
