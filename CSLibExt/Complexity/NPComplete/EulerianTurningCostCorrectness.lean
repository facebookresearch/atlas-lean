/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostApexPaths
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostBodyPaths

/-!
# Correctness of the degree-eight turning-cost graph

Under satisfying states, the body path pairing and a complementary pairing of the apex inputs
connect the spokes. Route the complementary pairing to the fixed caps. Every edge of the graph
can reach a spoke by selected turns, so these turns give a single Eulerian circuit of cost zero.
Conversely, a zero-cost circuit gives consistent variable states and cannot contain the closed
component produced by a false clause.

## References

[Ellis-Monaghan et al., *DNA origami and the complexity of Eulerian circuits with turning costs*
(§3.3, §5.2, proof of Theorem 4)][ellisMonaghan2013turningCosts].
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

variable {n : ℕ} (φ : TriangleFormula n)

/- A nonempty formula has a used variable and hence an apex spoke. -/
theorem apexPorts_length_pos_of_length_pos (hne : 0 < φ.length) : 0 < φ.apexPorts.length := by
  let c : Fin φ.length := ⟨0, hne⟩
  let v := φ.variableOf (c, 0)
  have h : 0 < (φ.apexSlots v).length := by rw [φ.apexSlots_length]; omega
  exact List.length_pos_of_mem (φ.mem_apexPorts ⟨v, ⟨0, h⟩⟩)

private theorem lift_reachable {V V' : Type*} {G : SimpleGraph V} {H : SimpleGraph V'}
    (f : V → V') (hlift : ∀ {a b}, G.Adj a b → H.Reachable (f a) (f b))
    {a b : V} (h : G.Reachable a b) : H.Reachable (f a) (f b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hlift h).trans ih

/-- **A satisfying assignment yields a zero-cost Eulerian circuit.**
A nonempty satisfiable triangle formula gives a zero-cost Eulerian circuit in the
constructed, loopless multigraph of maximum degree eight. This result for the adapted graph
is derived here from the source's analogous converse arguments, using the fixed-width slots,
variable rings and explicit finite switch schedule of this construction.

Source: [Ellis-Monaghan et al., *DNA origami and the complexity of Eulerian circuits with
turning costs*
(§3.3, proof of Theorem 1, p. 6;
§5.2, proof of Theorem 4, p. 11)][ellisMonaghan2013turningCosts]. -/
theorem exists_zeroCostCircuit_of_satisfiable (hne : 0 < φ.length)
    (hsat : ∃ assignment : Fin n → Bool, ∀ t ∈ φ, t.Satisfies assignment) :
    ∃ (u : φ.ReductionVertex) (p : φ.reductionGraph.IndexedWalk u u),
      p.IsEulerian ∧ p.turningCost φ.reductionCosts = 0 := by
  classical
  obtain ⟨a, ha⟩ := hsat
  let state (v : φ.UsedVariable) := a v.val
  have hs : φ.OpensEveryClause state := φ.opensEveryClause_of_satisfies a ha
  let p := φ.bodyPairing state hs
  let A := φ.apexEvenOrder
  let p' := A.symm.trans (p.trans A)
  have hpp (i : Fin (2 * (φ.apexPorts.length / 2))) : A.symm (p' i) = p (A.symm i) :=
    A.symm_apply_apply _
  have hpI : Function.Involutive p' := by
    intro i
    apply A.symm.injective
    rw [hpp, hpp, φ.bodyPairing_involutive state hs]
  have hpN (i : Fin (2 * (φ.apexPorts.length / 2))) : p' i ≠ i := by
    intro h
    have he := congrArg A.symm h
    rw [hpp] at he
    exact φ.bodyPairing_ne_self state hs (A.symm i) he
  have hpos := φ.apexPorts_length_pos_of_length_pos hne
  have hh : 0 < φ.apexPorts.length / 2 := by
    obtain ⟨k, hk⟩ := φ.apexPorts_length_even
    omega
  obtain ⟨join', hjI, hjN, hconn⟩ := exists_joining_pairing hh p' hpI hpN
  let join := A.trans (join'.trans A.symm)
  have hjj (i : Fin φ.apexPorts.length) : A (join i) = join' (A i) := A.apply_symm_apply _
  have hjInv : Function.Involutive join := by
    intro i
    apply A.injective
    rw [hjj, hjj, hjI]
  have hjNe (i : Fin φ.apexPorts.length) : join i ≠ i := by
    intro h
    have he := congrArg A h
    rw [hjj] at he
    exact hjN (A i) he
  obtain ⟨moves, -, hroute⟩ := exists_pairing_route_switchSchedule join φ.capPartner hjInv
    φ.capPartner_involutive hjNe φ.capPartner_ne_self
  let σ := (moves.map fun x => Equiv.swap x.1 x.2).prod
  obtain ⟨active, hforward⟩ := SwitchNetwork.universal_forwardThrough σ
  obtain ⟨T, hT, hzero, hJ, hS⟩ := φ.exists_prescribedTurnSystems state active
  have hb (i : Fin φ.apexPorts.length) :
      (φ.TurnGraph T).Reachable (φ.spokeEdge i) (φ.spokeEdge (p i)) := by
    have he := (φ.bodyConnects_bodyPartner state hs (φ.apexWireEquiv i)).spokes_reachable φ T
      hT hJ hs
    change (φ.TurnGraph T).Reachable (φ.spokeEdge i)
      (φ.spokeEdge (φ.apexWireEquiv.symm (φ.bodyPartner state (φ.apexWireEquiv i))))
    simpa only [Equiv.symm_apply_apply] using he
  have hj (i : Fin φ.apexPorts.length) :
      (φ.TurnGraph T).Reachable (φ.spokeEdge i) (φ.spokeEdge (join i)) := by
    apply φ.spokes_reachable_of_paired_outputs T hT active hS
    change φ.capPartner (SwitchNetwork.forwardThrough (switchSchedule φ.apexPorts.length)
        active (switchSchedule φ.apexPorts.length).length i) =
      SwitchNetwork.forwardThrough (switchSchedule φ.apexPorts.length)
        active (switchSchedule φ.apexPorts.length).length (join i)
    rw [hforward]
    exact (hroute i).symm
  let G := twoPairGraph p' join' hpI hjI hpN hjN
  have hglue {i j : Fin (2 * (φ.apexPorts.length / 2))} (h : G.Adj i j) :
      (φ.TurnGraph T).Reachable (φ.spokeEdge (A.symm i)) (φ.spokeEdge (A.symm j)) := by
    change p' i = j ∨ join' i = j at h
    rcases h with h | h
    · have he := congrArg A.symm h
      rw [hpp] at he
      simpa only [he] using hb (A.symm i)
    · have he : join (A.symm i) = A.symm j := by
        apply A.injective
        rw [hjj, A.apply_symm_apply, A.apply_symm_apply, h]
      simpa only [he] using hj (A.symm i)
  have hsp (i j : Fin φ.apexPorts.length) :
      (φ.TurnGraph T).Reachable (φ.spokeEdge i) (φ.spokeEdge j) := by
    have he := lift_reachable (fun k => φ.spokeEdge (A.symm k)) hglue (hconn (A i) (A j))
    simpa only [Equiv.symm_apply_apply] using he
  have hcover (e : φ.ReductionEdge) : ∃ i, (φ.TurnGraph T).Reachable e (φ.spokeEdge i) := by
    rcases e with ⟨v, e⟩ | (q | (w | (s | c)))
    · exact φ.ringEdge_reaches_spoke T hT state hJ hs v e
    · exact φ.clauseEdge_reaches_spoke T hT state hJ hs q
    · exact φ.wire_reaches_spoke T hT active hS w
    · exact ⟨s, .rfl⟩
    · exact φ.cap_reaches_spoke T hT active hS c
  let root : Fin φ.apexPorts.length := ⟨0, hpos⟩
  let : Nonempty φ.ReductionEdge := ⟨φ.spokeEdge root⟩
  have hCG : (φ.TurnGraph T).Connected := by
    refine ((φ.TurnGraph T).connected_iff_exists_forall_reachable).mpr ⟨φ.spokeEdge root, ?_⟩
    intro e
    obtain ⟨i, hi⟩ := hcover e
    exact (hsp root i).trans hi.symm
  exact φ.reductionGraph.exists_zeroCostCircuit_of_connected_transitionGraph T hT
    φ.reductionCosts hzero ((φ.reductionGraph.transitionGraph_connected_iff_pairGraph T hT).mpr hCG)

/-- **Zero-cost circuits characterize satisfiability of prepared triangles.**
For a nonempty triangle formula, the degree-eight graph admits a zero-cost Eulerian circuit
exactly when the formula is satisfiable. This decision equivalence is derived here from the
finite construction and the description of its tours.

Source: The graph construction follows [Ellis-Monaghan et al., *DNA origami
and the complexity of Eulerian circuits with turning costs*
(§5.2, Theorem 4)][ellisMonaghan2013turningCosts]. -/
theorem exists_zeroCostCircuit_iff_satisfiable (hne : 0 < φ.length) :
    (∃ (u : φ.ReductionVertex) (p : φ.reductionGraph.IndexedWalk u u),
      p.IsEulerian ∧ p.turningCost φ.reductionCosts = 0) ↔
      ∃ assignment : Fin n → Bool, ∀ t ∈ φ, t.Satisfies assignment := by
  classical
  exact ⟨fun ⟨_, _, he, hz⟩ => φ.satisfiable_of_reductionGraph_zeroCostCircuit he hz,
    φ.exists_zeroCostCircuit_of_satisfiable hne⟩

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
