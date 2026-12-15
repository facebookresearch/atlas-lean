/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostBodyTurns

/-!
# The body paths cover the edges outside the switch network

At an unsatisfied corner the variable-ring join connects its incoming and outgoing clause
edges. At satisfied corners the two sides attach to apex spokes. Every clause edge can reach
an open corner, while every ring edge can reach one of its terminals. The resulting body
pairing is therefore realized by selected turns and the body has no component without a spoke.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

variable {n : ℕ} (φ : TriangleFormula n)

/-- An abstract clause side has the same clause connector as the corresponding ring end. -/
theorem clauseEdge_triangleSideEdge (c : Fin φ.length) (s : TriangleSide) :
    φ.clauseEdge (c, triangleSideEdge s) = φ.clauseEdge (φ.cornerConnector (c, s.1) s.2) := by
  rcases s with ⟨j, s⟩
  unfold triangleSideEdge cornerConnector
  split <;> rfl

private theorem reach_map_of_adj_reach {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : V → V') (hmap : ∀ {a b}, G.Adj a b → G'.Reachable (f a) (f b))
    {a b : V} (h : G.Reachable a b) : G'.Reachable (f a) (f b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons adj _ ih => exact (hmap adj).trans ih

/-- Reachability in a triangle cut at its satisfied corners lifts to the selected-turn graph. -/
theorem clauseContinuation_reaches (T : φ.ReductionVertex → Finset (Sym2 φ.ReductionEdge))
    (hT : ∀ v, φ.reductionGraph.IsTransitionSystem v (T v)) (state : φ.UsedVariable → Bool)
    (hJ : ∀ v k p, φ.selectedJunctionPair state v k p ∈ T (φ.junctionVertex v k))
    (c : Fin φ.length) {e f : Fin 3}
    (h : (triangleContinuation (φ.openedCorners state c)).Reachable e f) :
    (φ.TurnGraph T).Reachable (φ.clauseEdge (c, e)) (φ.clauseEdge (c, f)) := by
  refine reach_map_of_adj_reach (fun j => φ.clauseEdge (c, j)) (fun {a b} ha => ?_) h
  obtain ⟨j, hclosed, horient⟩ := (triangleTurn_eq_true_iff _ _ _).mp ha
  have hn : state (φ.variableOf (c, j)) ≠ (φ.literalAt (c, j)).2 := of_decide_eq_false hclosed
  have hmate := (φ.externalMate_corner_pair_iff state (c, j)).mpr hn
  have toStart := (φ.clauseEnd_reaches_connector T hT (c, j) 0).symm
  have through := φ.endEdge_reachable_of_externalMate T state hJ hmate
  have toEnd := φ.clauseEnd_reaches_connector T hT (c, j) 1
  have hp : (φ.TurnGraph T).Reachable (φ.clauseEdge (c, junctionRingPrev j))
      (φ.clauseEdge (c, j)) := toStart.trans (through.trans toEnd)
  rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hp
  · exact hp.symm

/-- Every clause edge reaches a spoke along the selected turns when all clauses have an open
corner. -/
theorem clauseEdge_reaches_spoke (T : φ.ReductionVertex → Finset (Sym2 φ.ReductionEdge))
    (hT : ∀ v, φ.reductionGraph.IsTransitionSystem v (T v)) (state : φ.UsedVariable → Bool)
    (hJ : ∀ v k p, φ.selectedJunctionPair state v k p ∈ T (φ.junctionVertex v k))
    (hs : φ.OpensEveryClause state) (q : φ.Corner) :
    ∃ i, (φ.TurnGraph T).Reachable (φ.clauseEdge q) (φ.spokeEdge i) := by
  obtain ⟨c, e⟩ := q
  let l := openSidesInComponent (φ.openedCorners state c) e
  have hlen : l.length = 2 := openSidesInComponent_length _ (hs c) e
  let s := l.get ⟨0, by omega⟩
  have hmem : s ∈ l := List.get_mem _ _
  change s ∈ openSidesInComponent _ _ at hmem
  simp only [openSidesInComponent, List.mem_filter, Bool.and_eq_true] at hmem
  obtain ⟨a, ha⟩ := φ.externalMate_corner_of_true state (c, s.1) s.2
    (of_decide_eq_true hmem.2.1)
  let i := φ.apexWireEquiv.symm a
  have he : φ.apexWireEquiv i = a := φ.apexWireEquiv.apply_symm_apply a
  have htri := (triangleReach_iff _ _ _).mp hmem.2.2
  refine ⟨i, (φ.clauseContinuation_reaches T hT state hJ c htri).trans ?_⟩
  rw [φ.clauseEdge_triangleSideEdge]
  refine (φ.clauseEnd_reaches_connector T hT (c, s.1) s.2).symm.trans
    ((φ.endEdge_reachable_of_externalMate T state hJ ha).trans ?_)
  simpa only [he] using φ.apexEnd_reaches_spoke T hT i

/-- Every ring edge reaches a spoke even if the edge initially follows a clause connector. -/
theorem ringEdge_reaches_spoke (T : φ.ReductionVertex → Finset (Sym2 φ.ReductionEdge))
    (hT : ∀ v, φ.reductionGraph.IsTransitionSystem v (T v)) (state : φ.UsedVariable → Bool)
    (hJ : ∀ v k p, φ.selectedJunctionPair state v k p ∈ T (φ.junctionVertex v k))
    (hs : φ.OpensEveryClause state) (v : φ.UsedVariable) (e : JunctionRingEdge (φ.ringSize v)) :
    ∃ i, (φ.TurnGraph T).Reachable (φ.ringEdge v e) (φ.spokeEdge i) := by
  obtain ⟨⟨q, s⟩ | a, ha⟩ := φ.ringEdge_reaches_end T state hJ v e
  · obtain ⟨i, hi⟩ := φ.clauseEdge_reaches_spoke T hT state hJ hs (φ.cornerConnector q s)
    exact ⟨i, ha.trans ((φ.clauseEnd_reaches_connector T hT q s).trans hi)⟩
  · refine ⟨φ.apexWireEquiv.symm a, ha.trans ?_⟩
    simpa only [Equiv.apply_symm_apply] using φ.apexEnd_reaches_spoke T hT (φ.apexWireEquiv.symm a)

/-- If the body pairing connects two input ports, their spokes are connected by selected turns
of the assembled graph. -/
theorem BodyConnects.spokes_reachable (T : φ.ReductionVertex → Finset (Sym2 φ.ReductionEdge))
    (hT : ∀ v, φ.reductionGraph.IsTransitionSystem v (T v)) {state : φ.UsedVariable → Bool}
    (hJ : ∀ v k p, φ.selectedJunctionPair state v k p ∈ T (φ.junctionVertex v k))
    (hs : φ.OpensEveryClause state) {a b : φ.ApexPort} (h : φ.BodyConnects state a b) :
    (φ.TurnGraph T).Reachable (φ.spokeEdge (φ.apexWireEquiv.symm a))
      (φ.spokeEdge (φ.apexWireEquiv.symm b)) := by
  have ends (i : φ.ApexPort) : (φ.TurnGraph T).Reachable (φ.endEdge (.inr i))
      (φ.spokeEdge (φ.apexWireEquiv.symm i)) := by
    simpa only [Equiv.apply_symm_apply] using φ.apexEnd_reaches_spoke T hT (φ.apexWireEquiv.symm i)
  refine (ends a).symm.trans (Reachable.trans ?_ (ends b))
  cases h with
  | throughRing he => exact φ.endEdge_reachable_of_externalMate T state hJ he
  | throughClause c s ho hx hy =>
    let t := openSideMate (φ.openedCorners state c) s
    have h1 := φ.endEdge_reachable_of_externalMate T state hJ hx
    have h2 := φ.clauseEnd_reaches_connector T hT (c, s.1) s.2
    have h3 := φ.clauseEnd_reaches_connector T hT (c, t.1) t.2
    have h4 := φ.endEdge_reachable_of_externalMate T state hJ hy
    have hr := (triangleReach_iff _ _ _).mp (openSideMate_properties _ (hs c) s ho).2.1
    have hh := φ.clauseContinuation_reaches T hT state hJ c hr
    rw [φ.clauseEdge_triangleSideEdge, φ.clauseEdge_triangleSideEdge] at hh
    exact h1.trans (h2.trans (hh.trans (h3.symm.trans h4)))

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
