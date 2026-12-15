/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostBodyMatching
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClosedClause
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostLocalTurns

/-!
# Lifting body paths to the graph of selected turns

Identify each clause side and apex port with its terminal ring edge. The fixed-point-free
endpoint pairing within a variable ring is realized by actual selected junction turns. At
its terminals the forced turns attach the clause connectors and apex spokes.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

variable {n : ℕ} (φ : TriangleFormula n)

/-- A spoke as an edge of the full graph. -/
def spokeEdge (i : Fin φ.apexPorts.length) : φ.ReductionEdge := .inr (.inr (.inr (.inl i)))

/-- A cap as an edge of the full graph. -/
def capEdge (i : Fin (φ.apexPorts.length / 2)) : φ.ReductionEdge := .inr (.inr (.inr (.inr i)))

/-- Enumerate the apex ports by the wire numbers in the constructed graph. -/
noncomputable def apexWireEquiv : Fin φ.apexPorts.length ≃ φ.ApexPort :=
  Equiv.ofBijective φ.apexPorts.get ⟨φ.apexPorts_nodup.injective_get, by
    intro a
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (φ.mem_apexPorts a)
    exact ⟨⟨j, hj⟩, he⟩⟩

/-- The ring edge at an original terminal slot. -/
def slotEdge (p : φ.TerminalSlot) : φ.ReductionEdge :=
  φ.ringEdge p.1 (.inr (variableTerminal p.2))

/-- The ring edge at a clause side or apex port. -/
def endEdge (a : φ.ExternalEnd) : φ.ReductionEdge := φ.slotEdge (φ.externalSlot a)

/-- The graph on original edge identities records selected turns, without incidence vertices. -/
abbrev TurnGraph (T : φ.ReductionVertex → Finset (Sym2 φ.ReductionEdge)) := transitionPairGraph T

/-- A specified turn in the assembled graph connects the two edge identities. -/
theorem turnGraph_reachable_of_mem (T : φ.ReductionVertex → Finset (Sym2 φ.ReductionEdge))
    {v : φ.ReductionVertex} {e f : φ.ReductionEdge} (h : s(e, f) ∈ T v) :
    (φ.TurnGraph T).Reachable e f := by
  classical
  by_cases hne : e = f
  · subst f
    exact ⟨.nil⟩
  · exact (show (φ.TurnGraph T).Adj e f from ⟨hne, v, h⟩).reachable

/-- The turns in a uniform ring are also turns of the full graph. -/
def ringTurnsHom (T : φ.ReductionVertex → Finset (Sym2 φ.ReductionEdge))
    (state : φ.UsedVariable → Bool)
    (hJ : ∀ v k p, φ.selectedJunctionPair state v k p ∈ T (φ.junctionVertex v k))
    (v : φ.UsedVariable) : junctionSegmentGraph (φ.ringSize v) (state v) →g φ.TurnGraph T :=
  ⟨φ.ringEdge v, by
    rintro e f ⟨hne, k, p, rfl, rfl⟩
    exact ⟨fun h => hne (φ.ringEdge_injective v h), φ.junctionVertex v k, hJ v k p⟩⟩

/-- Every ring edge reaches some external terminal of its own ring. -/
theorem ringEdge_reaches_end (T : φ.ReductionVertex → Finset (Sym2 φ.ReductionEdge))
    (state : φ.UsedVariable → Bool)
    (hJ : ∀ v k p, φ.selectedJunctionPair state v k p ∈ T (φ.junctionVertex v k))
    (v : φ.UsedVariable) (e : JunctionRingEdge (φ.ringSize v)) :
    ∃ a : φ.ExternalEnd, (φ.TurnGraph T).Reachable (φ.ringEdge v e) (φ.endEdge a) := by
  let k := junctionSegment (state v) e
  obtain ⟨slot, hs⟩ := variableTerminal_surjective (φ.occurrenceCount v) (k, !state v)
  let p : φ.TerminalSlot := ⟨v, slot⟩
  obtain ⟨a, ha⟩ := φ.externalSlotEquiv.surjective p
  change φ.externalSlot a = p at ha
  refine ⟨a, ?_⟩
  unfold endEdge
  rw [ha]
  change (φ.TurnGraph T).Reachable (φ.ringEdge v e)
    (φ.ringEdge v (.inr (variableTerminal slot)))
  rw [hs]
  exact ((junctionSegmentGraph_reachable_iff (state v) e (.inr (k, !state v))).mpr
    (junctionSegment_right_terminal (state v) k).symm).map (φ.ringTurnsHom T state hJ v)

/-- The two external ends paired by the variable-ring matching are connected by its turns. -/
theorem endEdge_reachable_of_externalMate (T : φ.ReductionVertex → Finset (Sym2 φ.ReductionEdge))
    (state : φ.UsedVariable → Bool)
    (hJ : ∀ v k p, φ.selectedJunctionPair state v k p ∈ T (φ.junctionVertex v k))
    {a b : φ.ExternalEnd} (h : φ.externalMate state a = b) :
    (φ.TurnGraph T).Reachable (φ.endEdge a) (φ.endEdge b) := by
  have he := congrArg φ.externalSlotEquiv h
  simp only [externalMate, Equiv.apply_symm_apply] at he
  change φ.terminalSlotMate state (φ.externalSlot a) = φ.externalSlot b at he
  unfold endEdge
  rw [← he]
  rcases φ.externalSlot a with ⟨v, p⟩
  change (φ.TurnGraph T).Reachable (φ.ringEdge v (.inr (variableTerminal p)))
    (φ.ringEdge v (.inr (variableTerminal (variableMate (state v) p))))
  have hs := (variableTerminal_segment_eq_iff (state v) p (variableMate (state v) p)).mpr
    (Or.inr rfl)
  exact ((junctionSegmentGraph_reachable_iff (state v) _ _).mpr hs.symm).map
    (φ.ringTurnsHom T state hJ v)

/-- The forced turn at a clause terminal attaches its ring edge to that side's clause edge. -/
theorem clauseEnd_reaches_connector (T : φ.ReductionVertex → Finset (Sym2 φ.ReductionEdge))
    (hT : ∀ v, φ.reductionGraph.IsTransitionSystem v (T v)) (q : φ.Corner) (s : Fin 2) :
    (φ.TurnGraph T).Reachable (φ.endEdge (.inl (q, s)))
      (φ.clauseEdge (φ.cornerConnector q s)) := by
  classical
  apply φ.turnGraph_reachable_of_mem
  exact φ.reductionGraph.mem_transitionSystem_of_degree_two (hT (.inl (φ.cornerPort q s)))
    (φ.reductionGraph_degree_variable_terminal _ _) (φ.cornerRingEdge_inc q s)
    (φ.cornerConnector_inc q s) Sum.inl_ne_inr

/-- The forced turn at a variable's apex terminal attaches its ring edge to its spoke. -/
theorem apexEnd_reaches_spoke (T : φ.ReductionVertex → Finset (Sym2 φ.ReductionEdge))
    (hT : ∀ v, φ.reductionGraph.IsTransitionSystem v (T v)) (i : Fin φ.apexPorts.length) :
    (φ.TurnGraph T).Reachable (φ.endEdge (.inr (φ.apexWireEquiv i))) (φ.spokeEdge i) := by
  classical
  let a := φ.apexWireEquiv i
  let p := φ.apexSlot a
  let vertex : φ.ReductionVertex := .inl (φ.apexTerminal a)
  have hd : φ.reductionGraph.degree vertex = 2 := φ.reductionGraph_degree_variable_terminal _ _
  have ringInc : φ.reductionGraph.Inc vertex (φ.slotEdge p) := by
    apply (φ.ringEdge_inc_iff _ _ _).mpr
    refine ⟨.inr (variableTerminal p.2), (junctionRing_inc_terminal_iff _ _ _ _).mpr rfl, rfl⟩
  have spokeInc : φ.reductionGraph.Inc vertex (φ.spokeEdge i) := Sym2.mem_mk_left _ _
  exact φ.turnGraph_reachable_of_mem T
    (φ.reductionGraph.mem_transitionSystem_of_degree_two (hT vertex) hd ringInc spokeInc
      Sum.inl_ne_inr)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
