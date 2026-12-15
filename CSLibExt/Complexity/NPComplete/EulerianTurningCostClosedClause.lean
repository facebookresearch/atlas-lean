/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostReadAssignment
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSlotTrace
public import MathlibExt.Combinatorics.SimpleGraph.EulerianTransitionGraph
import Mathlib.Tactic.FinCases

/-!
# A false clause isolates a closed portion of a tour

When every literal of a clause is false in the state read from a circuit, each corresponding
ring join has just the two terminals of that clause corner. The union of these three joins
and the three clause connectors is closed under the circuit's selected turns. An Eulerian
circuit cannot be confined to such a set because it must also traverse an apex spoke.

The closed-set argument is derived here from the unsatisfied-triangle argument.

## References

[Ellis-Monaghan et al., *DNA origami and the complexity of Eulerian circuits with turning costs*
(§3.3, proof of Theorem 1, p. 6)][ellisMonaghan2013turningCosts].
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

variable {n : ℕ} (φ : TriangleFormula n)

/-- The global name of a clause connector, indexed by its outgoing corner. -/
def clauseEdge (q : φ.Corner) : φ.ReductionEdge := .inr (.inl q)

/-- The endpoint pair of the global clause connector. -/
theorem clauseEdge_ends (q : φ.Corner) :
    φ.reductionGraph.ends (φ.clauseEdge q) =
      s(Sum.inl (φ.cornerPort q 1), Sum.inl (φ.cornerPort (q.1, junctionRingNext q.2) 0)) := rfl

/-- An incident vertex of a ring edge is a vertex of that same ring. -/
theorem ringEdge_inc_iff (v : φ.UsedVariable) (e : JunctionRingEdge (φ.ringSize v))
    (x : φ.ReductionVertex) :
    φ.reductionGraph.Inc x (φ.ringEdge v e) ↔
      ∃ t, (junctionRingGraph (φ.ringSize_ge_two v)).Inc t e ∧ x = Sum.inl ⟨v, t⟩ := by
  change (φ.variableGraph.extendVertices φ.reductionVariableEmbedding).Inc x ⟨v, e⟩ ↔ _
  rw [extendVertices_inc_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    let embed := componentEmbedding
      (Vertices := fun w : φ.UsedVariable => JunctionRingVertex (φ.ringSize w)) v
    change ((junctionRingGraph (φ.ringSize_ge_two v)).extendVertices embed).Inc y e at hy
    obtain ⟨t, ht, rfl⟩ := (extendVertices_inc_iff _ _ _ _).mp hy
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨v, t⟩, ?_, rfl⟩
    unfold variableGraph
    rwa [sigmaUnion_inc_mk]

/-- The terminal position in the variable ring corresponding to the indicated side of a corner. -/
def cornerTerminal (q : φ.Corner) (s : Fin 2) : Fin (φ.ringSize (φ.variableOf q)) × Bool :=
  variableTerminal (occurrencePort (φ.occurrenceIndex q) (φ.literalAt q).2 s)

/-- The ring edge at a specified side of a clause corner. -/
def cornerRingEdge (q : φ.Corner) (s : Fin 2) : φ.ReductionEdge :=
  φ.ringEdge (φ.variableOf q) (.inr (φ.cornerTerminal q s))

/-- The ring edge is incident to its corner terminal. -/
theorem cornerRingEdge_inc (q : φ.Corner) (s : Fin 2) :
    φ.reductionGraph.Inc (.inl (φ.cornerPort q s)) (φ.cornerRingEdge q s) := by
  apply (φ.ringEdge_inc_iff _ _ _).mpr
  let t := φ.cornerTerminal q s
  exact ⟨.inr t, (junctionRing_inc_terminal_iff _ _ _ _).mpr rfl, rfl⟩

/-- The clause connector at one side of a corner, with the incoming side using the preceding
corner's connector. -/
def cornerConnector (q : φ.Corner) (s : Fin 2) : φ.Corner :=
  if s = 0 then (q.1, junctionRingPrev q.2) else q

/-- The clause connector is incident to the corresponding corner terminal. -/
theorem cornerConnector_inc (q : φ.Corner) (s : Fin 2) :
    φ.reductionGraph.Inc (.inl (φ.cornerPort q s)) (φ.clauseEdge (φ.cornerConnector q s)) := by
  rw [φ.reductionGraph.inc_iff, φ.clauseEdge_ends, Sym2.mem_iff]
  fin_cases s
  · right
    change Sum.inl (φ.cornerPort q 0) =
      Sum.inl (φ.cornerPort (q.1, junctionRingNext (junctionRingPrev q.2)) 0)
    rw [junctionRingNext_prev]
  · left
    rfl

/-- A corner terminal has degree two, so its ring edge and its clause connector form a turn
of every Eulerian circuit. -/
theorem cornerTerminal_turn [DecidableEq φ.ReductionVertex] [DecidableEq φ.ReductionEdge]
    {u : φ.ReductionVertex} {p : φ.reductionGraph.IndexedWalk u u} (hp : p.IsEulerian)
    (q : φ.Corner) (s : Fin 2) :
    s(φ.cornerRingEdge q s, φ.clauseEdge (φ.cornerConnector q s)) ∈
      p.transitionSystem (.inl (φ.cornerPort q s)) := by
  apply mem_transitionSystem_of_degree_two φ.reductionGraph
    (isTransitionSystem_transitionSystem hp _)
  · exact φ.reductionGraph_degree_variable_terminal _ _
  · exact φ.cornerRingEdge_inc q s
  · exact φ.cornerConnector_inc q s
  · exact Sum.inl_ne_inr

/-- The label of a ring join includes its variable, so different variable rings never share a
join label. -/
abbrev JoinIndex := Σ v : φ.UsedVariable, Fin (φ.ringSize v)

/-- The join that contains the original ring edge. -/
def ringJoinIndex (state : φ.UsedVariable → Bool) (e : φ.VariableEdge) : φ.JoinIndex :=
  ⟨e.1, junctionSegment (state e.1) e.2⟩

/-- The join that contains a corner's incoming terminal. -/
def cornerJoinIndex (state : φ.UsedVariable → Bool) (q : φ.Corner) : φ.JoinIndex :=
  ⟨φ.variableOf q, junctionSegment (state (φ.variableOf q)) (.inr (φ.cornerTerminal q 0))⟩

/-- The edges of a clause's three joins and its three connectors. -/
def closedClauseEdges (state : φ.UsedVariable → Bool) (c : Fin φ.length) : Set φ.ReductionEdge :=
  {a | match a with
    | .inl e => ∃ j : Fin 3, φ.ringJoinIndex state e = φ.cornerJoinIndex state (c, j)
    | .inr (.inl q) => q.1 = c
    | .inr (.inr _) => False}

/-- When the literal of a corner is false, both of its terminal edges have its join label. -/
theorem cornerRingEdge_mem_closedClause (state : φ.UsedVariable → Bool) (q : φ.Corner)
    (hf : state (φ.variableOf q) ≠ (φ.literalAt q).2) (s : Fin 2) :
    φ.cornerRingEdge q s ∈ φ.closedClauseEdges state q.1 := by
  refine ⟨q.2, ?_⟩
  change (⟨φ.variableOf q,
      junctionSegment (state (φ.variableOf q)) (.inr (φ.cornerTerminal q s))⟩ : φ.JoinIndex) =
    ⟨φ.variableOf q, junctionSegment (state (φ.variableOf q)) (.inr (φ.cornerTerminal q 0))⟩
  fin_cases s
  · rfl
  · apply congrArg (fun t : Fin (φ.ringSize (φ.variableOf q)) =>
      (⟨φ.variableOf q, t⟩ : φ.JoinIndex))
    exact (variableTerminal_occurrence_segment_eq_iff (φ.occurrenceIndex q) hf _).mpr (Or.inr rfl)

/-- No Eulerian circuit whose junctions follow a uniform state at each ring can leave all three
literals of a clause false. The proof closes the clause's edges under the selected turns. -/
theorem false_of_closedClause [DecidableEq φ.ReductionVertex] [DecidableEq φ.ReductionEdge]
    {u : φ.ReductionVertex} {p : φ.reductionGraph.IndexedWalk u u} (hp : p.IsEulerian)
    (state : φ.UsedVariable → Bool)
    (hstate : ∀ v i j,
      s((φ.junctionPorts v i j).val, (φ.junctionPorts v i (junctionMate (state v) j)).val) ∈
        p.transitionSystem (φ.junctionVertex v i))
    (c : Fin φ.length)
    (hfalse : ∀ j : Fin 3, state (φ.variableOf (c, j)) ≠ (φ.literalAt (c, j)).2) : False := by
  let S := φ.closedClauseEdges state c
  let v₀ := φ.variableOf (c, 0)
  have hv₀ : 0 < (φ.apexSlots v₀).length := by rw [φ.apexSlots_length]; omega
  let port₀ : φ.ApexPort := ⟨v₀, ⟨0, hv₀⟩⟩
  have hsp : 0 < φ.apexPorts.length := List.length_pos_of_mem (φ.mem_apexPorts port₀)
  let bySpoke : φ.ReductionEdge := .inr (.inr (.inr (.inl ⟨0, hsp⟩)))
  have hin : φ.clauseEdge (c, 0) ∈ S := rfl
  have hout : bySpoke ∉ S := id
  refine false_of_eulerian_closed_edge_set φ.reductionGraph hp S hin hout ?_
  intro x a ha hS
  rcases a with ⟨v, e⟩ | (q | (wire | (spoke | cap)))
  · obtain ⟨j, hj⟩ : ∃ j : Fin 3, φ.ringJoinIndex state ⟨v, e⟩ =
        φ.cornerJoinIndex state (c, j) := hS
    obtain ⟨t, ht, rfl⟩ := (φ.ringEdge_inc_iff v e x).mp ha
    rcases t with i | ⟨i, b⟩
    · obtain ⟨k, hk⟩ := (φ.junctionPorts v i).surjective ⟨φ.ringEdge v e, ha⟩
      let matePort := junctionMate (state v) k
      let mateEdge := junctionRingPortEdge i matePort
      have hfirst : φ.ringEdge v (junctionRingPortEdge i k) = φ.ringEdge v e := by
        rw [← junctionPorts_val]
        exact congrArg Subtype.val hk
      have hseg : junctionSegment (state v) mateEdge = junctionSegment (state v) e :=
        (junctionSegment_port_mate (state v) i k).symm.trans
          (congrArg (junctionSegment (state v)) (φ.ringEdge_injective v hfirst))
      refine ⟨φ.ringEdge v mateEdge, ⟨j, ?_⟩, ?_⟩
      · exact (congrArg (Sigma.mk v) hseg).trans hj
      · have h := hstate v i k
        rw [junctionPorts_val, junctionPorts_val, hfirst] at h
        exact h
    · have he := (junctionRing_inc_terminal_iff (φ.ringSize_ge_two v) i b e).mp ht
      subst e
      have hv : v = φ.variableOf (c, j) := congrArg Sigma.fst hj
      subst v
      let q : φ.Corner := (c, j)
      have hjoin : junctionSegment (state (φ.variableOf q)) (.inr (i, b)) =
          junctionSegment (state (φ.variableOf q)) (.inr (φ.cornerTerminal q 0)) :=
        eq_of_heq (Sigma.mk.inj hj).2
      obtain ⟨slot, hslot⟩ :=
        variableTerminal_surjective (φ.occurrenceCount (φ.variableOf q)) (i, b)
      have hseg : junctionSegment (state (φ.variableOf q)) (.inr (variableTerminal slot)) =
          junctionSegment (state (φ.variableOf q)) (.inr (φ.cornerTerminal q 0)) :=
        congrArg (fun t => junctionSegment (state (φ.variableOf q)) (.inr t)) hslot |>.trans hjoin
      have hslot' :=
        (variableTerminal_occurrence_segment_eq_iff (φ.occurrenceIndex q) (hfalse j) slot).mp hseg
      have choose (s : Fin 2) (ht' : φ.cornerTerminal q s = (i, b)) :
          ∃ e' ∈ S, s(.inl ⟨φ.variableOf q, .inr (i, b)⟩, e') ∈
            p.transitionSystem (.inl ⟨φ.variableOf q, .inr (i, b)⟩) := by
        refine ⟨φ.clauseEdge (φ.cornerConnector q s), ?_, ?_⟩
        · change (φ.cornerConnector q s).1 = c
          fin_cases s <;> rfl
        · have hcorner : φ.cornerPort q s = ⟨φ.variableOf q, .inr (i, b)⟩ :=
            congrArg (fun t => Sigma.mk (φ.variableOf q) (Sum.inr t) :
              (Fin (φ.ringSize (φ.variableOf q)) × Bool) → φ.VariableVertex) ht'
          have hring : φ.cornerRingEdge q s = φ.ringEdge (φ.variableOf q) (.inr (i, b)) :=
            congrArg (fun t => φ.ringEdge (φ.variableOf q) (.inr t)) ht'
          simpa only [hcorner, hring, ringEdge] using φ.cornerTerminal_turn hp q s
      rcases hslot' with hs | hs
      · apply choose 0
        exact (congrArg variableTerminal hs).symm.trans hslot
      · apply choose 1
        exact (congrArg variableTerminal hs).symm.trans hslot
  · rcases q with ⟨k, j⟩
    have hk : k = c := hS
    subst k
    change φ.reductionGraph.Inc x (φ.clauseEdge (c, j)) at ha
    rw [φ.reductionGraph.inc_iff, φ.clauseEdge_ends, Sym2.mem_iff] at ha
    rcases ha with rfl | rfl
    · refine ⟨φ.cornerRingEdge (c, j) 1,
        φ.cornerRingEdge_mem_closedClause state (c, j) (hfalse j) 1, ?_⟩
      rw [Sym2.eq_swap]
      exact φ.cornerTerminal_turn hp (c, j) 1
    · refine ⟨φ.cornerRingEdge (c, junctionRingNext j) 0,
        φ.cornerRingEdge_mem_closedClause state (c, junctionRingNext j)
          (hfalse (junctionRingNext j)) 0, ?_⟩
      rw [Sym2.eq_swap]
      have h := φ.cornerTerminal_turn hp (c, junctionRingNext j) 0
      have hc' : φ.cornerConnector (c, junctionRingNext j) 0 = (c, j) := by
        change (c, junctionRingPrev (junctionRingNext j)) = (c, j)
        rw [junctionRingPrev_next]
      rwa [hc'] at h
  · exact hS.elim
  · exact hS.elim
  · exact hS.elim

/-- If the assembled graph admits a zero-cost Eulerian circuit, its triangle formula is
satisfiable. The values of variables not used by the formula are immaterial. -/
theorem satisfiable_of_reductionGraph_zeroCostCircuit {u : φ.ReductionVertex}
    {p : φ.reductionGraph.IndexedWalk u u} (hp : p.IsEulerian)
    (hz : p.turningCost φ.reductionCosts = 0) :
    ∃ assignment : Fin n → Bool, ∀ t ∈ φ, t.Satisfies assignment := by
  classical
  obtain ⟨state, hstate⟩ := φ.exists_variableAssignment_of_zeroCostCircuit hp hz
  let assignment (v : Fin n) := if h : ∃ q, q ∈ φ.occurrences v then state ⟨v, h⟩ else false
  refine ⟨assignment, fun t ht => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
  let c : Fin φ.length := ⟨k, hk⟩
  have hs : ∃ j : Fin 3, state (φ.variableOf (c, j)) = (φ.literalAt (c, j)).2 := by
    by_contra h
    exact φ.false_of_closedClause hp state hstate c (fun j hj => h ⟨j, hj⟩)
  obtain ⟨j, hj⟩ := hs
  refine ⟨j, ?_⟩
  change assignment (φ.literalAt (c, j)).1 = (φ.literalAt (c, j)).2
  have hocc : ∃ q, q ∈ φ.occurrences (φ.literalAt (c, j)).1 :=
    (φ.variableOf (c, j)).prop
  unfold assignment
  rw [dite_eq_left hocc]
  exact hj

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
