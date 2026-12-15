/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostBodyTurns
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostPairingPlan
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSwitchPaths

/-!
# Paths through the capped apex network

The input turn takes a spoke onto its wire. A selected switch permutation sends that wire to
an output, and the only turn at an output goes through the cap joining it to the adjacent
output. Thus the input pairing is the conjugate of the fixed output pairing by the forward
permutation. Every wire and cap is on a path from some spoke.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

variable {n : ℕ} (φ : TriangleFormula n)

/-- Number the wires by the even order used to define the alternating pairings. -/
def apexEvenOrder : Fin φ.apexPorts.length ≃ Fin (2 * (φ.apexPorts.length / 2)) :=
  finCongr (by obtain ⟨r, hr⟩ := φ.apexPorts_length_even; omega)

/-- The fixed pairing at the outputs: adjacent positions starting at an even index. -/
def capPartner : Equiv.Perm (Fin φ.apexPorts.length) :=
  φ.apexEvenOrder.trans
    ((⟨apexMate false, apexMate false, apexMate_involutive _ false,
      apexMate_involutive _ false⟩ : Equiv.Perm (Fin (2 * (φ.apexPorts.length / 2)))).trans
      φ.apexEvenOrder.symm)

/-- The output pairing is involutive. -/
theorem capPartner_involutive : Function.Involutive φ.capPartner := by
  intro i
  have h (j : Fin φ.apexPorts.length) :
      φ.apexEvenOrder (φ.capPartner j) = apexMate false (φ.apexEvenOrder j) :=
    φ.apexEvenOrder.apply_symm_apply _
  apply φ.apexEvenOrder.injective
  rw [h, h]
  exact apexMate_involutive _ false _

/-- The two outputs of a cap are distinct. -/
theorem capPartner_ne_self (i : Fin φ.apexPorts.length) : φ.capPartner i ≠ i := by
  intro h
  have he := congrArg φ.apexEvenOrder h
  change φ.apexEvenOrder (φ.apexEvenOrder.symm _) = _ at he
  rw [Equiv.apply_symm_apply] at he
  exact apexMate_ne_self false (φ.apexEvenOrder i) he

/-- Every output lies on a cap and its prescribed mate is the other endpoint of that cap. -/
theorem capPartner_ends (i : Fin φ.apexPorts.length) :
    ∃ c, (i = φ.capFirst c ∧ φ.capPartner i = φ.capSecond c) ∨
      (i = φ.capSecond c ∧ φ.capPartner i = φ.capFirst c) := by
  let r := φ.apexPorts.length / 2
  have hi := i.isLt
  have htotal : φ.apexPorts.length = 2 * r := by
    obtain ⟨k, hk⟩ := φ.apexPorts_length_even
    dsimp only [r]
    omega
  let c : Fin r := ⟨i.val / 2, by omega⟩
  refine ⟨c, ?_⟩
  let j := φ.apexEvenOrder i
  have hj : j.val = i.val := rfl
  have hm : (φ.capPartner i).val = (apexMate false j).val := rfl
  by_cases he : i.val % 2 = 0
  · have hp : evenCyclicSlot j = true := by simp [evenCyclicSlot, hj, he]
    have hstep : j.val + 1 < 2 * r := by omega
    have hnext : (junctionRingNext j).val = j.val + 1 := ite_eq_left hstep
    refine Or.inl ⟨Fin.ext (by change i.val = 2 * (i.val / 2); omega), ?_⟩
    apply Fin.ext
    change (φ.capPartner i).val = 2 * (i.val / 2) + 1
    rw [hm, apexMate, alternatingCyclicMate, Bool.not_false, ite_eq_left hp, hnext, hj]
    omega
  · have hp : evenCyclicSlot j ≠ true := by simp [evenCyclicSlot, hj, he]
    have hstep : j.val ≠ 0 := by omega
    have hprev : (junctionRingPrev j).val = j.val - 1 := ite_eq_right hstep
    refine Or.inr ⟨Fin.ext (by change i.val = 2 * (i.val / 2) + 1; omega), ?_⟩
    apply Fin.ext
    change (φ.capPartner i).val = 2 * (i.val / 2)
    rw [hm, apexMate, alternatingCyclicMate, Bool.not_false, ite_eq_right hp, hprev, hj]
    omega

/-- Following the body pairing acts as a permutation of the apex wire numbers. -/
noncomputable def bodyPairing (state : φ.UsedVariable → Bool) (hs : φ.OpensEveryClause state) :
    Equiv.Perm (Fin φ.apexPorts.length) :=
  φ.apexWireEquiv.trans
    ((⟨φ.bodyPartner state, φ.bodyPartner state, φ.bodyPartner_involutive state hs,
      φ.bodyPartner_involutive state hs⟩ : Equiv.Perm φ.ApexPort).trans φ.apexWireEquiv.symm)

/-- The body wire pairing is an involution. -/
theorem bodyPairing_involutive (state : φ.UsedVariable → Bool) (hs : φ.OpensEveryClause state) :
    Function.Involutive (φ.bodyPairing state hs) := by
  intro i
  have h (j : Fin φ.apexPorts.length) :
      φ.apexWireEquiv (φ.bodyPairing state hs j) = φ.bodyPartner state (φ.apexWireEquiv j) :=
    φ.apexWireEquiv.apply_symm_apply _
  apply φ.apexWireEquiv.injective
  rw [h, h]
  exact φ.bodyPartner_involutive state hs _

/-- No wire is paired to itself by the body. -/
theorem bodyPairing_ne_self (state : φ.UsedVariable → Bool) (hs : φ.OpensEveryClause state)
    (i : Fin φ.apexPorts.length) : φ.bodyPairing state hs i ≠ i := by
  intro h
  have he := congrArg φ.apexWireEquiv h
  change φ.apexWireEquiv (φ.apexWireEquiv.symm _) = _ at he
  rw [Equiv.apply_symm_apply] at he
  exact φ.bodyPartner_ne_self state hs (φ.apexWireEquiv i) he

/-- A spoke reaches the first segment of its wire through the input's degree-two turn. -/
theorem spoke_reaches_wireInput (T : φ.ReductionVertex → Finset (Sym2 φ.ReductionEdge))
    (hT : ∀ v, φ.reductionGraph.IsTransitionSystem v (T v)) (i : Fin φ.apexPorts.length) :
    (φ.TurnGraph T).Reachable (φ.spokeEdge i) (φ.wireEdge (0, i)) := by
  classical
  let x : φ.ReductionVertex := .inr (.inl i)
  apply φ.turnGraph_reachable_of_mem T
  exact φ.reductionGraph.mem_transitionSystem_of_degree_two (hT x)
    (φ.reductionGraph_degree_input i) (Sym2.mem_mk_right _ _)
    ((φ.wireEdge_inc _ _).mpr ((φ.apexNetwork.graph_inc_input_iff i _).mpr ⟨rfl, rfl⟩))
    (fun h => Sum.inr_ne_inl (Sum.inr.inj (Sum.inr.inj h)))

/-- Either endpoint of a cap reaches its last wire segment through the forced output turn. -/
theorem cap_reaches_wireOutput (T : φ.ReductionVertex → Finset (Sym2 φ.ReductionEdge))
    (hT : ∀ v, φ.reductionGraph.IsTransitionSystem v (T v)) (c : Fin (φ.apexPorts.length / 2))
    (i : Fin φ.apexPorts.length) (h : i = φ.capFirst c ∨ i = φ.capSecond c) :
    (φ.TurnGraph T).Reachable (φ.capEdge c)
      (φ.wireEdge (Fin.last φ.apexNetwork.schedule.length, i)) := by
  classical
  let x : φ.ReductionVertex := .inr (.inr (.inr i))
  have hc : φ.reductionGraph.Inc x (φ.capEdge c) := by
    change x ∈ s(Sum.inr (.inr (.inr (φ.capFirst c))), Sum.inr (.inr (.inr (φ.capSecond c))))
    rcases h with rfl | rfl
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _
  have hw : φ.reductionGraph.Inc x (φ.wireEdge (Fin.last φ.apexNetwork.schedule.length, i)) :=
    (φ.wireEdge_inc _ _).mpr ((φ.apexNetwork.graph_inc_output_iff i _).mpr ⟨rfl, rfl⟩)
  exact φ.turnGraph_reachable_of_mem T
    (φ.reductionGraph.mem_transitionSystem_of_degree_two (hT x)
      (φ.reductionGraph_degree_output i) hc hw
      (fun h => Sum.inr_ne_inl (Sum.inr.inj (Sum.inr.inj h))))

/-- The selected apex turns persist in the full graph of selected turns. -/
def wireTurnsHom (T : φ.ReductionVertex → Finset (Sym2 φ.ReductionEdge))
    (active : Fin φ.apexNetwork.schedule.length → Bool)
    (hS : ∀ k w, φ.selectedWirePair active k w ∈ T (.inr (φ.apexNetwork.layer k w))) :
    φ.apexNetwork.routeGraph active →g φ.TurnGraph T :=
  ⟨φ.wireEdge, by
    rintro e f ⟨k, i, h | h⟩
    · obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, .inr (φ.apexNetwork.layer k i), hS k i⟩
      intro h
      have hk := congrArg (fun e : φ.apexNetwork.Edge => e.1.val) (φ.wireEdge_injective h)
      change k.val = k.val + 1 at hk
      omega
    · obtain ⟨rfl, rfl⟩ := h
      have hs := hS k i
      rw [selectedWirePair, SwitchNetwork.selectedLayerPair, Sym2.map_mk, Sym2.eq_swap] at hs
      refine ⟨?_, .inr (φ.apexNetwork.layer k i), hs⟩
      intro h
      have hk := congrArg (fun e : φ.apexNetwork.Edge => e.1.val) (φ.wireEdge_injective h)
      change k.val + 1 = k.val at hk
      omega⟩

/-- Any wire segment reaches a spoke at the input of its selected path. -/
theorem wire_reaches_spoke (T : φ.ReductionVertex → Finset (Sym2 φ.ReductionEdge))
    (hT : ∀ v, φ.reductionGraph.IsTransitionSystem v (T v))
    (active : Fin φ.apexNetwork.schedule.length → Bool)
    (hS : ∀ k w, φ.selectedWirePair active k w ∈ T (.inr (φ.apexNetwork.layer k w)))
    (e : φ.apexNetwork.Edge) : ∃ i, (φ.TurnGraph T).Reachable (φ.wireEdge e) (φ.spokeEdge i) := by
  let i := φ.apexNetwork.routeInput active e
  have hp : (φ.apexNetwork.routeGraph active).Reachable e (0, i) := by
    apply (φ.apexNetwork.routeGraph_reachable_iff active _ _).mpr
    change i = (SwitchNetwork.forwardThrough φ.apexNetwork.schedule active 0).symm i
    rw [SwitchNetwork.forwardThrough]
    rfl
  exact ⟨i, (hp.map (φ.wireTurnsHom T active hS)).trans (φ.spoke_reaches_wireInput T hT i).symm⟩

/-- Every cap reaches a spoke through the wire at either of its outputs. -/
theorem cap_reaches_spoke (T : φ.ReductionVertex → Finset (Sym2 φ.ReductionEdge))
    (hT : ∀ v, φ.reductionGraph.IsTransitionSystem v (T v))
    (active : Fin φ.apexNetwork.schedule.length → Bool)
    (hS : ∀ k w, φ.selectedWirePair active k w ∈ T (.inr (φ.apexNetwork.layer k w)))
    (c : Fin (φ.apexPorts.length / 2)) :
    ∃ i, (φ.TurnGraph T).Reachable (φ.capEdge c) (φ.spokeEdge i) := by
  let w := φ.capFirst c
  obtain ⟨i, hi⟩ := φ.wire_reaches_spoke T hT active hS (Fin.last _, w)
  exact ⟨i, (φ.cap_reaches_wireOutput T hT c w (Or.inl rfl)).trans hi⟩

/-- If the forward permutation sends two inputs to mated cap outputs, their spokes are joined
by the selected turns of the capped network. -/
theorem spokes_reachable_of_paired_outputs (T : φ.ReductionVertex → Finset (Sym2 φ.ReductionEdge))
    (hT : ∀ v, φ.reductionGraph.IsTransitionSystem v (T v))
    (active : Fin φ.apexNetwork.schedule.length → Bool)
    (hS : ∀ k w, φ.selectedWirePair active k w ∈ T (.inr (φ.apexNetwork.layer k w)))
    (i j : Fin φ.apexPorts.length)
    (h : φ.capPartner (SwitchNetwork.forwardThrough φ.apexNetwork.schedule active
        φ.apexNetwork.schedule.length i) =
      SwitchNetwork.forwardThrough φ.apexNetwork.schedule active φ.apexNetwork.schedule.length j) :
    (φ.TurnGraph T).Reachable (φ.spokeEdge i) (φ.spokeEdge j) := by
  let σ := SwitchNetwork.forwardThrough φ.apexNetwork.schedule active φ.apexNetwork.schedule.length
  let l := Fin.last φ.apexNetwork.schedule.length
  have hs (i : Fin φ.apexPorts.length) :
      (φ.TurnGraph T).Reachable (φ.spokeEdge i) (φ.wireEdge (l, σ i)) :=
    (φ.spoke_reaches_wireInput T hT i).trans
      ((φ.apexNetwork.routeGraph_reachable_to_output active i).map (φ.wireTurnsHom T active hS))
  obtain ⟨c, hc⟩ := φ.capPartner_ends (σ i)
  change φ.capPartner (σ i) = σ j at h
  rw [h] at hc
  have hi : σ i = φ.capFirst c ∨ σ i = φ.capSecond c := hc.imp And.left And.left
  have hj : σ j = φ.capFirst c ∨ σ j = φ.capSecond c :=
    hc.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  exact (hs i).trans ((φ.cap_reaches_wireOutput T hT c (σ i) hi).symm.trans
    ((φ.cap_reaches_wireOutput T hT c (σ j) hj).trans (hs j).symm))

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
