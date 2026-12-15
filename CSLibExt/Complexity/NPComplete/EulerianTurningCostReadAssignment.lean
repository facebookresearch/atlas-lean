/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostReductionDegrees
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum

/-!
# Reading a variable's state from a zero-cost circuit

The connector edges do not touch the inner junctions of a variable ring. Their port lists and
turn costs are therefore unchanged in the assembled graph. A zero-cost Eulerian circuit must
make one of the two alternating choices at each junction, and the choices must agree around
the ring. This recovers one truth value per occurring variable.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

variable {n : ℕ} (φ : TriangleFormula n)

/-- The global vertex at an internal junction of a variable ring. -/
def junctionVertex (v : φ.UsedVariable) (i : Fin (φ.ringSize v)) : φ.ReductionVertex :=
  .inl ⟨v, .inl i⟩

/-- The global identity of an edge of a given variable ring. -/
def ringEdge (v : φ.UsedVariable) (e : JunctionRingEdge (φ.ringSize v)) : φ.ReductionEdge :=
  .inl ⟨v, e⟩

/-- Global names distinguish the local edge identities at a fixed variable. -/
theorem ringEdge_injective (v : φ.UsedVariable) : Function.Injective (φ.ringEdge v) := by
  intro e f h
  exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2

/-- Local ring incidences persist in the global graph. -/
@[simp]
theorem junctionVertex_inc_ringEdge (v : φ.UsedVariable) (i : Fin (φ.ringSize v))
    (e : JunctionRingEdge (φ.ringSize v)) :
    φ.reductionGraph.Inc (φ.junctionVertex v i) (φ.ringEdge v e) ↔
      (junctionRingGraph (φ.ringSize_ge_two v)).Inc (.inl i) e := by
  change (φ.variableGraph.extendVertices φ.reductionVariableEmbedding).Inc
    (φ.reductionVariableEmbedding ⟨v, .inl i⟩) ⟨v, e⟩ ↔ _
  rw [extendVertices_inc_apply, variableGraph, sigmaUnion_inc_mk]

/-- An internal junction has exactly its eight ring ports in the assembled graph. -/
noncomputable def junctionPorts (v : φ.UsedVariable) (i : Fin (φ.ringSize v)) :
    Fin 8 ≃ {e // φ.reductionGraph.Inc (φ.junctionVertex v i) e} := by
  let ringPorts := junctionRingPortEquiv (φ.ringSize_ge_two v) i
  let f (p : Fin 8) : {e // φ.reductionGraph.Inc (φ.junctionVertex v i) e} :=
    ⟨φ.ringEdge v (ringPorts p).val, (φ.junctionVertex_inc_ringEdge v i _).mpr (ringPorts p).prop⟩
  refine Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · intro a b h
    exact ringPorts.injective (Subtype.ext (φ.ringEdge_injective v (congrArg Subtype.val h)))
  · rw [Nat.card_fin]
    change 8 = Nat.card ({e | φ.reductionGraph.Inc (φ.junctionVertex v i) e} : Set _)
    rw [Nat.card_coe_set_eq, ← degree_eq_ncard_inc]
    exact (φ.reductionGraph_degree_junction v i).symm

@[simp]
theorem junctionPorts_val (v : φ.UsedVariable) (i : Fin (φ.ringSize v)) (p : Fin 8) :
    (φ.junctionPorts v i p).val = φ.ringEdge v (junctionRingPortEdge i p) := rfl

/-- At a junction in the assembled graph, a pair of ports is free exactly when adjacent. -/
theorem junctionPair_zero_iff (v : φ.UsedVariable) (i : Fin (φ.ringSize v)) (a b : Fin 8) :
    φ.reductionCosts (φ.junctionVertex v i)
      s((φ.junctionPorts v i a).val, (φ.junctionPorts v i b).val) = 0 ↔
      b = a + 1 ∨ b = a - 1 := by
  rw [junctionPorts_val, junctionPorts_val]
  change φ.reductionCosts (.inl ⟨v, .inl i⟩)
    s(φ.ringEdge v (junctionRingPortEdge i a), φ.ringEdge v (junctionRingPortEdge i b)) = 0 ↔ _
  rw [reductionCosts, Sym2.lift_mk]
  change (match φ.localVariableEdge v (φ.ringEdge v (junctionRingPortEdge i a)),
      φ.localVariableEdge v (φ.ringEdge v (junctionRingPortEdge i b)) with
    | some e, some f => junctionRingCosts (.inl i) s(e, f)
    | _, _ => 0) = 0 ↔ _
  have hk (p : Fin 8) : φ.localVariableEdge v (φ.ringEdge v (junctionRingPortEdge i p)) =
      some (junctionRingPortEdge i p) := by simp [ringEdge, localVariableEdge]
  rw [hk, hk]
  change junctionRingCosts (.inl i) s(junctionRingPortEdge i a, junctionRingPortEdge i b) = 0 ↔ _
  rw [junctionRingCosts_eq_zero_iff, junctionRingPortNumber_leftInverse (φ.ringSize_ge_two v) i a,
    junctionRingPortNumber_leftInverse (φ.ringSize_ge_two v) i b]

/-- A zero-cost Eulerian circuit on the assembled graph fixes one state per variable ring. -/
theorem exists_variableAssignment_of_zeroCostCircuit [DecidableEq φ.ReductionVertex]
    [DecidableEq φ.ReductionEdge] {u : φ.ReductionVertex}
    {p : φ.reductionGraph.IndexedWalk u u} (hp : p.IsEulerian)
    (hz : p.turningCost φ.reductionCosts = 0) :
    ∃ state : φ.UsedVariable → Bool, ∀ v i j,
      s((φ.junctionPorts v i j).val, (φ.junctionPorts v i (junctionMate (state v) j)).val) ∈
        p.transitionSystem (φ.junctionVertex v i) := by
  classical
  have hcost := (turningCost_eq_zero_iff_transitionSystem φ.reductionCosts hp).mp hz
  have hlocal (v : φ.UsedVariable) (i : Fin (φ.ringSize v)) :=
    exists_junction_state (φ.junctionPorts v i) (isTransitionSystem_transitionSystem hp _)
      (fun a b h => (φ.junctionPair_zero_iff v i a b).mp (hcost _ _ h))
  let selectState (v : φ.UsedVariable) (i : Fin (φ.ringSize v)) :=
    Classical.choose (hlocal v i)
  have hstate (v : φ.UsedVariable) (i : Fin (φ.ringSize v)) := Classical.choose_spec (hlocal v i)
  let root (v : φ.UsedVariable) : Fin (φ.ringSize v) := ⟨0, by have := φ.ringSize_ge_two v; omega⟩
  have hjoin (v : φ.UsedVariable) (i : Fin (φ.ringSize v)) (r : Fin 3) :
      (φ.junctionPorts v i (junctionRail true r)).val =
        (φ.junctionPorts v (junctionRingNext i) (junctionRail false r.rev)).val := by
    rw [junctionPorts_val, junctionPorts_val, junctionRingPortEdge_join]
  have hne (v : φ.UsedVariable) (i : Fin (φ.ringSize v)) :
      φ.junctionVertex v i ≠ φ.junctionVertex v (junctionRingNext i) := by
    intro h
    have hv : (Sum.inl i : JunctionRingVertex (φ.ringSize v)) = Sum.inl (junctionRingNext i) :=
      eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
    exact junctionRingNext_ne_self (φ.ringSize_ge_two v) i (Sum.inl.inj hv).symm
  refine ⟨fun v => selectState v (root v), fun v i j => ?_⟩
  have he := junctionRing_state_eq_of_isEulerian hp (φ.junctionVertex v) (φ.junctionPorts v)
    (selectState v) (hne v) (hjoin v) (hstate v) i (root v)
  simpa only [← he] using hstate v i j

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
