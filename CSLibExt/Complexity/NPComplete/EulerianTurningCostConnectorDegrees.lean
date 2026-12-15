/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostConstruction
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostTerminalInventory
import Mathlib.Data.List.Nodup

/-!
# Degrees of the added clause and apex connections

Each connector attaches once to a terminal. Clause connectors join distinct clause half-edges,
apex connectors match their enumerated variable terminals to equally indexed inputs, and cap
edges pair the outputs consecutively. These degree identities allow the internal graph degrees
to be added without duplicating a terminal incidence.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

variable {n : ℕ} (φ : TriangleFormula n)

private theorem degree_one_of_inc_iff {V E : Type*} (M : EdgeIndexedMultigraph V E)
    (v : V) (e₀ : E) (h : ∀ e, M.Inc v e ↔ e = e₀) : M.degree v = 1 := by
  rw [degree_eq_ncard_inc]
  have hset : {e | M.Inc v e} = {e₀} := Set.ext fun e =>
    (h e).trans Set.mem_singleton_iff.symm
  rw [hset, Set.ncard_singleton]

private theorem degree_zero_of_not_inc {V E : Type*} (M : EdgeIndexedMultigraph V E)
    (v : V) (h : ∀ e, ¬M.Inc v e) : M.degree v = 0 := by
  rw [degree_eq_ncard_inc]
  have hset : {e | M.Inc v e} = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
  rw [hset, Set.ncard_empty]

/-- Exactly the outgoing clause edge is incident to its corner's outgoing terminal. -/
theorem clause_inc_outgoing_iff (q e : φ.Corner) :
    φ.clauseConnections.Inc (φ.cornerPort q 1) e ↔ e = q := by
  change φ.cornerPort q 1 ∈ s(φ.cornerPort e 1,
    φ.cornerPort (e.1, junctionRingNext e.2) 0) ↔ _
  rw [Sym2.mem_iff]
  constructor
  · rintro (h | h)
    · have hp : (q, (1 : Fin 2)) = (e, (1 : Fin 2)) := φ.cornerPort_injective h
      exact (congrArg Prod.fst hp).symm
    · have hp : (q, (1 : Fin 2)) = ((e.1, junctionRingNext e.2), (0 : Fin 2)) :=
        φ.cornerPort_injective h
      exact ((by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.snd hp)).elim
  · rintro rfl
    exact Or.inl rfl

/-- Exactly the preceding clause edge is incident to a corner's incoming terminal. -/
theorem clause_inc_incoming_iff (q e : φ.Corner) :
    φ.clauseConnections.Inc (φ.cornerPort q 0) e ↔ e = (q.1, junctionRingPrev q.2) := by
  change φ.cornerPort q 0 ∈ s(φ.cornerPort e 1,
    φ.cornerPort (e.1, junctionRingNext e.2) 0) ↔ _
  rw [Sym2.mem_iff]
  constructor
  · rintro (h | h)
    · have hp : (q, (0 : Fin 2)) = (e, (1 : Fin 2)) := φ.cornerPort_injective h
      exact ((by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd hp)).elim
    · have hp : (q, (0 : Fin 2)) = ((e.1, junctionRingNext e.2), (0 : Fin 2)) :=
        φ.cornerPort_injective h
      have hq : q = (e.1, junctionRingNext e.2) := congrArg Prod.fst hp
      refine Prod.ext (congrArg Prod.fst hq).symm ?_
      have hnext : q.2 = junctionRingNext e.2 := congrArg Prod.snd hq
      rw [hnext, junctionRingPrev_next]
  · rintro rfl
    exact Or.inr (by rw [junctionRingNext_prev])

/-- Any clause terminal receives exactly one clause connector. -/
theorem clause_degree_cornerPort (q : φ.Corner) (side : Fin 2) :
    φ.clauseConnections.degree (φ.cornerPort q side) = 1 := by
  fin_cases side
  · exact degree_one_of_inc_iff _ _ _ (φ.clause_inc_incoming_iff q)
  · exact degree_one_of_inc_iff _ _ _ (φ.clause_inc_outgoing_iff q)

/-- No clause connector reaches a variable's apex terminal. -/
theorem clause_degree_apexTerminal (p : φ.ApexPort) :
    φ.clauseConnections.degree (φ.apexTerminal p) = 0 := by
  apply degree_zero_of_not_inc
  intro e h
  change φ.apexTerminal p ∈ s(φ.cornerPort e 1,
    φ.cornerPort (e.1, junctionRingNext e.2) 0) at h
  rcases Sym2.mem_iff.mp h with h | h <;> exact φ.apexTerminal_ne_cornerPort p _ _ h

/-- The spoke of the corresponding index is the only connector incident to an apex input. -/
theorem spoke_degree_input (j : Fin φ.apexPorts.length) :
    φ.spokeConnections.degree (.inr (.inl j)) = 1 := by
  apply degree_one_of_inc_iff _ _ j
  intro i
  change Sum.inr (Sum.inl j) ∈
    s(Sum.inl (φ.apexTerminal (φ.apexPorts.get i)), Sum.inr (Sum.inl i)) ↔ i = j
  simp only [Sym2.mem_iff, Sum.inr_ne_inl, Sum.inr.injEq, Sum.inl.injEq, false_or]
  exact eq_comm

/-- Each variable's apex terminal receives exactly its enumerated spoke. -/
theorem spoke_degree_apexTerminal (p : φ.ApexPort) :
    φ.spokeConnections.degree (.inl (φ.apexTerminal p)) = 1 := by
  obtain ⟨i, hi, hp⟩ := List.mem_iff_getElem.mp (φ.mem_apexPorts p)
  let j : Fin φ.apexPorts.length := ⟨i, hi⟩
  have hp' : φ.apexPorts.get j = p := hp
  apply degree_one_of_inc_iff _ _ j
  intro e
  change Sum.inl (φ.apexTerminal p) ∈
    s(Sum.inl (φ.apexTerminal (φ.apexPorts.get e)), Sum.inr (Sum.inl e)) ↔ e = j
  simp only [Sym2.mem_iff, Sum.inl.injEq, Sum.inl_ne_inr, or_false]
  constructor
  · intro h
    have he := (φ.apexTerminal_injective h).symm.trans hp'.symm
    exact φ.apexPorts_nodup.injective_get he
  · rintro rfl
    rw [hp']

/-- No apex spoke is incident to any clause terminal. -/
theorem spoke_degree_cornerPort (q : φ.Corner) (side : Fin 2) :
    φ.spokeConnections.degree (.inl (φ.cornerPort q side)) = 0 := by
  apply degree_zero_of_not_inc
  intro e h
  change Sum.inl (φ.cornerPort q side) ∈
    s(Sum.inl (φ.apexTerminal (φ.apexPorts.get e)), Sum.inr (Sum.inl e)) at h
  rcases Sym2.mem_iff.mp h with h | h
  · exact φ.apexTerminal_ne_cornerPort _ q side (Sum.inl.inj h).symm
  · exact Sum.inl_ne_inr h

/-- Every output index lies in exactly one of the adjacent pairs joined by the cap edges. -/
theorem cap_degree_output (w : Fin φ.apexPorts.length) :
    φ.capConnections.degree (.inr (.inr (.inr w))) = 1 := by
  obtain ⟨r, hr⟩ := φ.apexPorts_length_even
  have hw := w.isLt
  let wpair : Fin (φ.apexPorts.length / 2) := ⟨w.val / 2, by omega⟩
  apply degree_one_of_inc_iff _ _ wpair
  intro e
  change Sum.inr (Sum.inr (Sum.inr w)) ∈
    s(Sum.inr (Sum.inr (Sum.inr (φ.capFirst e))),
      Sum.inr (Sum.inr (Sum.inr (φ.capSecond e)))) ↔ e = wpair
  simp only [Sym2.mem_iff, Sum.inr.injEq]
  constructor
  · rintro (h | h)
    · have hv := congrArg Fin.val h
      change w.val = 2 * e.val at hv
      exact Fin.ext (by change e.val = w.val / 2; omega)
    · have hv := congrArg Fin.val h
      change w.val = 2 * e.val + 1 at hv
      exact Fin.ext (by change e.val = w.val / 2; omega)
  · rintro rfl
    by_cases h : w.val % 2 = 0
    · exact Or.inl (Fin.ext (by change w.val = 2 * (w.val / 2); omega))
    · exact Or.inr (Fin.ext (by change w.val = 2 * (w.val / 2) + 1; omega))

/-- A vertex other than an output endpoint is not incident to a cap edge. -/
theorem cap_degree_outside (v : φ.ReductionVertex)
    (hv : ∀ w, v ≠ .inr (.inr (.inr w))) : φ.capConnections.degree v = 0 := by
  apply degree_zero_of_not_inc
  intro e h
  change v ∈ s(Sum.inr (Sum.inr (Sum.inr (φ.capFirst e))),
    Sum.inr (Sum.inr (Sum.inr (φ.capSecond e)))) at h
  exact (Sym2.mem_iff.mp h).elim (hv _) (hv _)

/-- A vertex outside both kinds of spoke endpoint is not incident to any spoke connector. -/
theorem spoke_degree_outside (v : φ.ReductionVertex)
    (ha : ∀ p, v ≠ .inl (φ.apexTerminal p)) (hi : ∀ i, v ≠ .inr (.inl i)) :
    φ.spokeConnections.degree v = 0 := by
  apply degree_zero_of_not_inc
  intro e h
  change v ∈ s(Sum.inl (φ.apexTerminal (φ.apexPorts.get e)), Sum.inr (Sum.inl e)) at h
  exact (Sym2.mem_iff.mp h).elim (ha _) (hi _)

private def isRingTerminal (v : φ.VariableVertex) : Bool :=
  match v.2 with
  | .inl _ => false
  | .inr _ => true

/-- A clause connector is never incident to the interior of a variable ring. -/
theorem clause_degree_junction (v : φ.UsedVariable) (k : Fin (φ.ringSize v)) :
    φ.clauseConnections.degree ⟨v, .inl k⟩ = 0 := by
  apply degree_zero_of_not_inc
  intro e h
  change Sigma.mk v (Sum.inl k) ∈
    s(φ.cornerPort e 1, φ.cornerPort (e.1, junctionRingNext e.2) 0) at h
  rcases Sym2.mem_iff.mp h with h | h
  all_goals
    have he := congrArg φ.isRingTerminal h
    change false = true at he
    cases he

/-- A spoke is never incident to the interior of a variable ring. -/
theorem spoke_degree_junction (v : φ.UsedVariable) (k : Fin (φ.ringSize v)) :
    φ.spokeConnections.degree (.inl ⟨v, .inl k⟩) = 0 := by
  apply φ.spoke_degree_outside
  · intro p h
    have he := congrArg φ.isRingTerminal (Sum.inl.inj h)
    change false = true at he
    cases he
  · exact fun _ => Sum.inl_ne_inr

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
