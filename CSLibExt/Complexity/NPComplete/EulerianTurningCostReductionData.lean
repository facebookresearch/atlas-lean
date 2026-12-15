/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCorrectness
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostEnumeration
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostNumberedGraph
import Mathlib.Data.Sigma.Basic

/-!
# Numbered graph data for the turning-cost reduction

Choose an explicit order of the endpoints of every constructed edge. Number its two vertices
using the vertex enumeration, retaining edge order separately. The resulting canonical
edge and cost rows preserve the costs of all actual turns. The encoder gives every other
pair zero cost so that no nonincident or diagonal records need be emitted.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.OrderedEnumeration

variable {n : ℕ} (φ : TriangleFormula n)

/-- An orientation used only to print the two endpoints of each undirected edge. -/
def orderedEnds : φ.ReductionEdge → φ.ReductionVertex × φ.ReductionVertex
  | .inl ⟨v, .inl (i, _)⟩ => (.inl ⟨v, .inl i⟩, .inl ⟨v, .inl (junctionRingNext i)⟩)
  | .inl ⟨v, .inr (i, b)⟩ => (.inl ⟨v, .inl i⟩, .inl ⟨v, .inr (i, b)⟩)
  | .inr (.inl q) => (.inl (φ.cornerPort q 1), .inl (φ.cornerPort (q.1, junctionRingNext q.2) 0))
  | .inr (.inr (.inl w)) => (.inr (φ.apexNetwork.inputEnd w), .inr (φ.apexNetwork.outputEnd w))
  | .inr (.inr (.inr (.inl i))) =>
    (.inl (φ.apexTerminal (φ.apexPorts.get i)), .inr (.inl i))
  | .inr (.inr (.inr (.inr i))) =>
    (.inr (.inr (.inr (φ.capFirst i))), .inr (.inr (.inr (φ.capSecond i))))

/-- Forgetting the print orientation gives the original endpoints of the edge. -/
theorem orderedEnds_eq (e : φ.ReductionEdge) :
    φ.reductionGraph.ends e = s((φ.orderedEnds e).1, (φ.orderedEnds e).2) := by
  rcases e with ⟨_, (⟨_, _⟩ | ⟨_, _⟩)⟩ | (_ | (_ | (_ | _))) <;> rfl

/-- The two printed endpoints are distinct since the reduction graph is loopless. -/
theorem orderedEnds_ne (e : φ.ReductionEdge) : (φ.orderedEnds e).1 ≠ (φ.orderedEnds e).2 := by
  intro h
  exact φ.reductionGraph.loopless e _ ((φ.orderedEnds_eq e).trans (by rw [h]))

/-- Every turn cost of the construction is zero or one. -/
theorem reductionCosts_zero_or_one (x : φ.ReductionVertex) (p : Sym2 φ.ReductionEdge) :
    φ.reductionCosts x p = 0 ∨ φ.reductionCosts x p = 1 := by
  rcases x with ⟨v, (i | t)⟩ | w
  · obtain ⟨⟨a, b⟩, hp⟩ := Sym2.mk_surjective p
    change s(a, b) = p at hp
    subst p
    simp only [reductionCosts, Sym2.lift_mk]
    let c := match φ.localVariableEdge v a, φ.localVariableEdge v b with
      | some a', some b' => junctionRingCosts (.inl i) s(a', b')
      | _, _ => 0
    change c = 0 ∨ c = 1
    dsimp only [c]
    cases φ.localVariableEdge v a <;> cases φ.localVariableEdge v b
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · simp only [junctionRingCosts, Sym2.lift_mk]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- Compare numbered vertices without using classical choice. -/
instance reductionVertexDecidableEq : DecidableEq φ.ReductionVertex := by
  letI : DecidableEq φ.VariableVertex :=
    @Sigma.instDecidableEqSigma φ.UsedVariable _ inferInstance (fun v =>
      inferInstanceAs (DecidableEq (JunctionRingVertex (φ.ringSize v))))
  exact inferInstanceAs (DecidableEq (φ.VariableVertex ⊕ φ.apexNetwork.Vertex))

/-- Compare numbered edge identities, including the index within each parallel group. -/
instance reductionEdgeDecidableEq : DecidableEq φ.ReductionEdge := by
  letI : DecidableEq φ.VariableEdge :=
    @Sigma.instDecidableEqSigma φ.UsedVariable _ inferInstance (fun v =>
      inferInstanceAs (DecidableEq (JunctionRingEdge (φ.ringSize v))))
  exact inferInstanceAs (DecidableEq (φ.VariableEdge ⊕ (φ.Corner ⊕ (φ.apexNetwork.Edge ⊕
    (Fin φ.apexPorts.length ⊕ Fin (φ.apexPorts.length / 2))))))

/-- Test whether the pair is a possible turn: it has two distinct edges incident at `v`. -/
def relevantTurn (v : φ.ReductionVertex) (e f : φ.ReductionEdge) : Prop :=
  e ≠ f ∧ (v = (φ.orderedEnds e).1 ∨ v = (φ.orderedEnds e).2) ∧
    (v = (φ.orderedEnds f).1 ∨ v = (φ.orderedEnds f).2)

instance decidableRelevantTurn (v : φ.ReductionVertex) (e f : φ.ReductionEdge) :
    Decidable (φ.relevantTurn v e f) := by
  unfold relevantTurn
  infer_instance

/-- The executable relevance test is exactly the distinct-incidence condition. -/
theorem relevantTurn_iff (v : φ.ReductionVertex) (e f : φ.ReductionEdge) :
    φ.relevantTurn v e f ↔ e ≠ f ∧ φ.reductionGraph.Inc v e ∧ φ.reductionGraph.Inc v f := by
  rw [φ.reductionGraph.inc_iff, φ.reductionGraph.inc_iff, φ.orderedEnds_eq, φ.orderedEnds_eq,
    Sym2.mem_iff, Sym2.mem_iff]
  rfl

/-- Give cost zero to every pair that cannot be used as a turn. -/
def sparseReductionCosts : TurningCosts φ.ReductionVertex φ.ReductionEdge := fun v =>
  Sym2.lift ⟨fun e f => if φ.relevantTurn v e f then φ.reductionCosts v s(e, f) else 0,
    by
      intro e f
      have h : φ.relevantTurn v e f = φ.relevantTurn v f e := by
        apply propext
        simp only [relevantTurn]
        exact and_congr ne_comm and_comm
      dsimp only
      by_cases he : φ.relevantTurn v e f
      · rw [ite_eq_left he, ite_eq_left (Eq.mp h he), Sym2.eq_swap]
      · rw [ite_eq_right he, ite_eq_right (fun hf => he (Eq.mpr h hf))]⟩

/-- The canonical presentation of the sparse cost on an unordered pair. -/
theorem sparseReductionCosts_mk (v : φ.ReductionVertex) (e f : φ.ReductionEdge) :
    φ.sparseReductionCosts v s(e, f) =
      if φ.relevantTurn v e f then φ.reductionCosts v s(e, f) else 0 := rfl

/-- The sparse and original costs agree on every pair used by the circuit. -/
theorem sparseReductionCosts_eq_of_turn {u : φ.ReductionVertex}
    {p : φ.reductionGraph.IndexedWalk u u} (hp : p.IsEulerian) (v : φ.ReductionVertex)
    (s : Sym2 φ.ReductionEdge) (h : s ∈ p.transitionSystem v) :
    φ.sparseReductionCosts v s = φ.reductionCosts v s := by
  obtain ⟨a, b, rfl, hne, ha, hb⟩ := (isTransitionSystem_transitionSystem hp v).1 s h
  rw [φ.sparseReductionCosts_mk, ite_eq_left ((φ.relevantTurn_iff v a b).mpr ⟨hne, ha, hb⟩)]

/-- Ignoring the costs of unused pairs preserves the zero-cost circuit test. -/
theorem sparseReductionCosts_zero_iff {u : φ.ReductionVertex}
    {p : φ.reductionGraph.IndexedWalk u u} (hp : p.IsEulerian) :
    p.turningCost φ.sparseReductionCosts = 0 ↔ p.turningCost φ.reductionCosts = 0 := by
  rw [turningCost_eq_zero_iff_transitionSystem _ hp, turningCost_eq_zero_iff_transitionSystem _ hp]
  constructor <;> intro hz v s hs
  · rw [← φ.sparseReductionCosts_eq_of_turn hp v s hs]
    exact hz v s hs
  · rw [φ.sparseReductionCosts_eq_of_turn hp v s hs]
    exact hz v s hs

/-- The sparse turn costs still take only the values zero and one. -/
theorem sparseReductionCosts_zero_or_one (v : φ.ReductionVertex) (p : Sym2 φ.ReductionEdge) :
    φ.sparseReductionCosts v p = 0 ∨ φ.sparseReductionCosts v p = 1 := by
  obtain ⟨⟨a, b⟩, hp⟩ := Sym2.mk_surjective p
  change s(a, b) = p at hp
  subst p
  rw [φ.sparseReductionCosts_mk]
  split
  · exact φ.reductionCosts_zero_or_one v s(a, b)
  · exact Or.inl rfl

/-- A variable junction with an ordered pair of its numbered local ports. -/
abbrev LocalTurnCandidate := (Σ v : φ.UsedVariable, Fin (φ.ringSize v)) × Fin 8 × Fin 8

/-- List only the fixed-size port pairs at actual variable junctions. -/
def localTurnCandidates : OrderedEnumeration φ.LocalTurnCandidate :=
  (φ.usedVariableEnumeration.sigma (fun v => fin (φ.ringSize v))).prod ((fin 8).prod (fin 8))

/-- Translate one local candidate to its global vertex and edge numbers. -/
def numberedTurnCandidate (p : φ.LocalTurnCandidate) :
    Fin φ.reductionVertices.entries.length × Fin φ.reductionEdges.entries.length ×
      Fin φ.reductionEdges.entries.length :=
  (φ.reductionVertices.numbering (φ.junctionVertex p.1.1 p.1.2),
    φ.reductionEdges.numbering (φ.ringEdge p.1.1 (junctionRingPortEdge p.1.2 p.2.1)),
    φ.reductionEdges.numbering (φ.ringEdge p.1.1 (junctionRingPortEdge p.1.2 p.2.2)))

/-- Candidates are listed in junction-then-port order, with no duplicate global triples. -/
def reductionTurnCandidates : List (Fin φ.reductionVertices.entries.length ×
    Fin φ.reductionEdges.entries.length × Fin φ.reductionEdges.entries.length) :=
  φ.localTurnCandidates.entries.map φ.numberedTurnCandidate

theorem reductionTurnCandidates_nodup : φ.reductionTurnCandidates.Nodup := by
  apply φ.localTurnCandidates.nodup.map
  rintro ⟨⟨v, i⟩, a, b⟩ ⟨⟨w, j⟩, c, d⟩ h
  have hx := φ.reductionVertices.numbering.injective (congrArg Prod.fst h)
  have hxy : (⟨v, Sum.inl i⟩ : φ.VariableVertex) = ⟨w, Sum.inl j⟩ := Sum.inl.inj hx
  have hv : v = w := congrArg Sigma.fst hxy
  subst w
  have he : (Sum.inl i : JunctionRingVertex (φ.ringSize v)) = Sum.inl j :=
    eq_of_heq (Sigma.mk.inj hxy).2
  have hk := Sum.inl.inj he
  subst j
  have he₁ := φ.reductionEdges.numbering.injective
    (congrArg (fun p => p.2.1) h)
  have he₂ := φ.reductionEdges.numbering.injective
    (congrArg (fun p => p.2.2) h)
  have hleft : Function.Injective (junctionRingPortEdge i) :=
    (junctionRingPortNumber_leftInverse (φ.ringSize_ge_two v) i).injective
  exact Prod.ext rfl (Prod.ext (hleft (φ.ringEdge_injective v he₁))
    (hleft (φ.ringEdge_injective v he₂)))

/-- Every triple of cost one is among these local candidates; all other vertices are free. -/
theorem mem_reductionTurnCandidates_of_cost_one
    (v : Fin φ.reductionVertices.entries.length) (a b : Fin φ.reductionEdges.entries.length)
    (h : φ.sparseReductionCosts (φ.reductionVertices.numbering.symm v)
      (Sym2.map φ.reductionEdges.numbering.symm s(a, b)) = 1) :
    (v, a, b) ∈ φ.reductionTurnCandidates := by
  let x := φ.reductionVertices.numbering.symm v
  let e := φ.reductionEdges.numbering.symm a
  let f := φ.reductionEdges.numbering.symm b
  have hc : φ.sparseReductionCosts x s(e, f) = 1 := h
  rw [φ.sparseReductionCosts_mk] at hc
  have htrue : φ.relevantTurn x e f := by
    by_contra hn
    rw [ite_eq_right hn] at hc
    exact zero_ne_one hc
  rw [ite_eq_left htrue] at hc
  obtain ⟨-, he, hf⟩ := (φ.relevantTurn_iff x e f).mp htrue
  have hj : ∃ v i, x = φ.junctionVertex v i := by
    rcases x with ⟨v, i | t⟩ | w
    · exact ⟨v, i, rfl⟩
    · exact (zero_ne_one hc).elim
    · exact (zero_ne_one hc).elim
  obtain ⟨w, i, hx⟩ := hj
  rw [hx] at he hf
  obtain ⟨p, hp⟩ := (φ.junctionPorts w i).surjective ⟨e, he⟩
  obtain ⟨q, hq⟩ := (φ.junctionPorts w i).surjective ⟨f, hf⟩
  refine List.mem_map.mpr ⟨⟨⟨w, i⟩, p, q⟩, φ.localTurnCandidates.complete _, ?_⟩
  have hpe : φ.ringEdge w (junctionRingPortEdge i p) = e := congrArg Subtype.val hp
  have hqf : φ.ringEdge w (junctionRingPortEdge i q) = f := congrArg Subtype.val hq
  change (φ.reductionVertices.numbering (φ.junctionVertex w i),
    φ.reductionEdges.numbering (φ.ringEdge w (junctionRingPortEdge i p)),
    φ.reductionEdges.numbering (φ.ringEdge w (junctionRingPortEdge i q))) = (v, a, b)
  rw [← hx, hpe, hqf]
  simp only [x, e, f, Equiv.apply_symm_apply]

/-- Construct the ordered numbered graph used by the bitstring encoder. -/
def numberedReduction :
    NumberedGraph φ.reductionVertices.entries.length φ.reductionEdges.entries.length where
  endpoint k :=
    let e := φ.reductionEdges.numbering.symm k
    (φ.reductionVertices.numbering (φ.orderedEnds e).1,
      φ.reductionVertices.numbering (φ.orderedEnds e).2)
  loopless k h := φ.orderedEnds_ne (φ.reductionEdges.numbering.symm k)
    (φ.reductionVertices.numbering.injective h)
  weight v p := φ.sparseReductionCosts (φ.reductionVertices.numbering.symm v)
    (Sym2.map φ.reductionEdges.numbering.symm p)
  zero_one v p := φ.sparseReductionCosts_zero_or_one (φ.reductionVertices.numbering.symm v)
    (Sym2.map φ.reductionEdges.numbering.symm p)
  turnCandidates := some φ.reductionTurnCandidates
  turnCandidates_nodup xs he := by
    obtain rfl := Option.some.inj he
    exact φ.reductionTurnCandidates_nodup
  turnCandidates_cover xs he v e f _ h := by
    obtain rfl := Option.some.inj he
    exact φ.mem_reductionTurnCandidates_of_cost_one v e f h

/-- The numbered graph is a relabeling of the original graph, with both edge and vertex
identities numbered by their enumerations. -/
def numberedReduction_relabeling : Relabeling φ.reductionGraph φ.numberedReduction.graph where
  vertex := φ.reductionVertices.numbering
  edge := φ.reductionEdges.numbering
  ends_eq e := by
    rw [φ.orderedEnds_eq, Sym2.map_mk]
    change s(φ.reductionVertices.numbering
        (φ.orderedEnds (φ.reductionEdges.numbering.symm (φ.reductionEdges.numbering e))).1,
      φ.reductionVertices.numbering
        (φ.orderedEnds (φ.reductionEdges.numbering.symm (φ.reductionEdges.numbering e))).2) = _
    rw [Equiv.symm_apply_apply]

/-- The relabeling preserves the sparse costs, which agree with the original costs on turns. -/
theorem numberedReduction_relabeling_costs (v : φ.ReductionVertex) (p : Sym2 φ.ReductionEdge) :
    φ.numberedReduction.weight (φ.numberedReduction_relabeling.vertex v)
      (Sym2.map φ.numberedReduction_relabeling.edge p) = φ.sparseReductionCosts v p := by
  obtain ⟨⟨a, b⟩, hp⟩ := Sym2.mk_surjective p
  change s(a, b) = p at hp
  subst p
  simp only [numberedReduction, numberedReduction_relabeling, Sym2.map_mk, Equiv.symm_apply_apply]

/-- The zero-budget turning-cost instance for a prepared triangle formula. -/
def reductionData : TurningCostInstance := φ.numberedReduction.instanceData

/-- On a nonempty prepared formula, the exact canonical target encoding accepts precisely if
that formula is satisfiable. -/
theorem reductionData_accepts_iff (hne : 0 < φ.length) :
    zeroOneEulerianTurningCostMaxDegreeEightDec (bitEncode φ.reductionData) = true ↔
      ∃ a : Fin n → Bool, ∀ t ∈ φ, t.Satisfies a := by
  have hd (v : Fin φ.reductionVertices.entries.length) :
      0 < φ.numberedReduction.graph.degree v ∧ Even (φ.numberedReduction.graph.degree v) ∧
        φ.numberedReduction.graph.degree v ≤ 8 := by
    obtain ⟨u, rfl⟩ := φ.numberedReduction_relabeling.vertex.surjective v
    rw [φ.numberedReduction_relabeling.degree_eq]
    exact φ.reductionGraph_degree_pos_even_le u
  unfold reductionData
  rw [φ.numberedReduction.instanceData_accepts_iff hd,
    ← φ.numberedReduction_relabeling.exists_zeroCostCircuit_iff φ.sparseReductionCosts
      φ.numberedReduction.weight φ.numberedReduction_relabeling_costs,
    ← φ.exists_zeroCostCircuit_iff_satisfiable hne]
  constructor <;> rintro ⟨u, p, hp, hz⟩
  · exact ⟨u, p, hp, (φ.sparseReductionCosts_zero_iff hp).mp hz⟩
  · exact ⟨u, p, hp, (φ.sparseReductionCosts_zero_iff hp).mpr hz⟩

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
