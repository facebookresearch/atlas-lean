/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MonopolarGraphRecognitionDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MonopolarGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MonopolarGraphRecognitionInstance) :
    monopolarGraphRecognitionDec (bitEncode i) = true ↔
      WellFormed i ∧ MonopolarGraphRecognitionFeasible i := by
  simp [monopolarGraphRecognitionDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`. -/
private abbrev edge : MonopolarGraphRecognitionInstance := (2, [(0, 1)])

/-- The wheel `W₄`: the square `1 - 3 - 2 - 4 - 1` and a hub `0` joined to all four. -/
private abbrev wheel : MonopolarGraphRecognitionInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4)])

/-- A graph is not monopolar when the complement of every independent set, given by its
indicator `s`, contains an induced path `u - v - w`. -/
private theorem not_isMonopolar {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ s : Fin n → Bool, (∀ u v, s u = true → s v = true → ¬ G.Adj u v) →
      ∃ u v w, s u = false ∧ s v = false ∧ s w = false ∧ u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧
        ¬ G.Adj u w) :
    ¬ ThreeColorabilityMonopolar.IsMonopolar G := by
  classical
  rintro ⟨A, hA, hc⟩
  obtain ⟨u, v, w, hu, hv, hw, huw, huv, hvw, hnuw⟩ := h (fun x => decide (x ∈ A))
    (fun u v hu hv hadj => hA (by simpa using hu) (by simpa using hv) hadj.ne hadj)
  simp only [decide_eq_false_iff_not] at hu hv hw
  have hr : (G.induce Aᶜ).Reachable ⟨u, hu⟩ ⟨w, hw⟩ :=
    (show (G.induce Aᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv).reachable.trans
      (show (G.induce Aᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw).reachable
  exact hnuw (hc ⟨u, hu⟩ ⟨w, hw⟩ (fun e => huw (congrArg Subtype.val e)) hr)

/-- The edge is well formed. -/
private theorem edge_wellFormed : WellFormed edge := by unfold WellFormed; decide

/-- The edge is monopolar: the empty stable set leaves the edge itself, a clique. -/
private theorem edge_feasible : MonopolarGraphRecognitionFeasible edge := by
  refine ⟨∅, by simp, fun u v huv _ => ?_⟩
  have hne : u.1 ≠ v.1 := fun e => huv (Subtype.ext e)
  show (Graph edge).Adj u.1 v.1
  revert hne
  generalize u.1 = a
  generalize v.1 = b
  intro hne
  fin_cases a <;> fin_cases b <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The decision problem accepts the edge. -/
example : monopolarGraphRecognitionDec (bitEncode edge) = true := by
  simp [monopolarGraphRecognitionDec, bitDecode_bitEncode, edge_wellFormed, edge_feasible]

set_option synthInstance.maxSize 4096 in
/-- The wheel is not monopolar: removing any stable set leaves an induced path on three
vertices (checked over all `32` vertex subsets). -/
private theorem wheel_infeasible : ¬ MonopolarGraphRecognitionFeasible wheel := by
  apply not_isMonopolar
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

/-- The decision problem rejects the well-formed wheel. -/
example : WellFormed wheel ∧ monopolarGraphRecognitionDec (bitEncode wheel) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [monopolarGraphRecognitionDec, bitDecode_bitEncode, wheel_infeasible]⟩

/-- Malformed: a self-loop. The graph drops it, leaving one vertex, which is monopolar, so the
feasibility predicate accepts the instance; `WellFormed` rejects it. -/
example : MonopolarGraphRecognitionFeasible ((1, [(0, 0)]) : MonopolarGraphRecognitionInstance) ∧
    monopolarGraphRecognitionDec
      (bitEncode ((1, [(0, 0)]) : MonopolarGraphRecognitionInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)]) : MonopolarGraphRecognitionInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨∅, by simp, fun u v huv _ => absurd (Subsingleton.elim u v) huv⟩, ?_⟩
  simp [monopolarGraphRecognitionDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : monopolarGraphRecognitionDec [true] = false := by
  have h : bitDecode (α := MonopolarGraphRecognitionInstance) [true] = none := rfl
  simp [monopolarGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MonopolarGraphRecognition
