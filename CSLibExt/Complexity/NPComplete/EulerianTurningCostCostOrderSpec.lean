/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCostPortSpec

/-!
# Local port rows in the exact sparse cost-table order

The target already enumerates ring junctions and then ports. Apply the exact local test to each
candidate in that order; this is equality of emitted rows, not just equality of their set or of
the accepted language. In particular the smaller global edge index is always printed first.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open SimpleGraph Machine
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.OrderedEnumeration

variable {n : ℕ} (φ : TriangleFormula n)

/-- The mathematical list consumed by the local sparse-cost emitter. -/
def numberedLocalCostRows : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  φ.usedVariables.flatMap fun v => (List.finRange (φ.ringSize v)).flatMap fun i =>
    localCostRows (3 * φ.ringJunctionOffset v + i.val) (φ.numberedCostPortBases v i)

/-- Whether the numbered graph stores a cost one at an already ordered candidate. -/
abbrev NumberedCostPresent
    (key : Fin φ.reductionVertices.entries.length × Fin φ.reductionEdges.entries.length ×
      Fin φ.reductionEdges.entries.length) : Prop :=
  key.2.1 ≤ key.2.2 ∧ φ.numberedReduction.weight key.1 s(key.2.1, key.2.2) = 1

/-- The semantic candidate filter and the arithmetic local port filter pick the same row. -/
theorem numberedCandidate_eq_localCostRow (v : φ.UsedVariable) (i : Fin (φ.ringSize v))
    (p q : Fin 8) :
    let key := φ.numberedTurnCandidate (⟨v, i⟩, p, q)
    (if φ.NumberedCostPresent key then some (key.1.val, key.2.1.val, key.2.2.val, 1, 1)
      else none) =
      localCostRow (3 * φ.ringJunctionOffset v + i.val) (φ.numberedCostPortBases v i) p q := by
  let k := φ.numberedTurnCandidate (⟨v, i⟩, p, q)
  let a := costPortLabel (φ.numberedCostPortBases v i) p
  let b := costPortLabel (φ.numberedCostPortBases v i) q
  let j := 3 * φ.ringJunctionOffset v + i.val
  have hv : k.1.val = j := φ.reductionJunction_numbering v i
  have ha : k.2.1.val = a := φ.reductionRingPort_numbering v i p
  have hb : k.2.2.val = b := φ.reductionRingPort_numbering v i q
  have hw := φ.numberedReduction_relabeling_costs (φ.junctionVertex v i)
    s(φ.ringEdge v (junctionRingPortEdge i p), φ.ringEdge v (junctionRingPortEdge i q))
  change φ.numberedReduction.weight k.1 s(k.2.1, k.2.2) = _ at hw
  have hc : φ.numberedReduction.weight k.1 s(k.2.1, k.2.2) = 1 ↔ CostPairEligible p q := by
    rw [hw]
    exact φ.sparseReductionCosts_ports_eq_one v i p q
  have h : φ.NumberedCostPresent k ↔ CostPairEligible p q ∧ a ≤ b := by
    change k.2.1.val ≤ k.2.2.val ∧ _ ↔ _
    rw [ha, hb, hc, and_comm]
  change (if φ.NumberedCostPresent k then some (k.1.val, k.2.1.val, k.2.2.val, 1, 1) else none) =
    (if CostPairEligible p q ∧ a ≤ b then some (j, a, b, 1, 1) else none)
  by_cases ht : φ.NumberedCostPresent k
  · rw [ite_eq_left ht, ite_eq_left (h.mp ht), hv, ha, hb]
  · rw [ite_eq_right ht, ite_eq_right (h.not.mp ht)]

/-- The graph's cost rows are exactly the concatenation of these small local blocks. -/
theorem numberedReduction_costRows_eq : φ.numberedReduction.costRows = φ.numberedLocalCostRows := by
  let K := Fin φ.reductionVertices.entries.length × Fin φ.reductionEdges.entries.length ×
    Fin φ.reductionEdges.entries.length
  let value (k : K) : ℕ × ℕ × ℕ × ℕ × ℕ := (k.1.val, k.2.1.val, k.2.2.val, 1, 1)
  have hSelect (xs : List K) : ((xs.filter fun k => decide (φ.NumberedCostPresent k)).map value) =
      xs.filterMap (fun k => if φ.NumberedCostPresent k then some (value k) else none) := by
    induction xs with
    | nil => rfl
    | cons k ks ih =>
      by_cases h : φ.NumberedCostPresent k
      · simp only [List.filter_cons, decide_eq_true h, ite_true, List.map_cons, List.filterMap_cons,
          ite_eq_left h, ih]
      · simp only [List.filter_cons, decide_eq_false h, Bool.false_eq_true, ite_false,
          List.filterMap_cons, ite_eq_right h, ih]
  change ((φ.reductionTurnCandidates.filter fun k =>
    decide (φ.NumberedCostPresent k)).map value) = _
  rw [hSelect, reductionTurnCandidates, List.filterMap_map]
  let portPairs := (List.finRange 8).product (List.finRange 8)
  let junctions := φ.usedVariables.flatMap (fun v =>
    (List.finRange (φ.ringSize v)).map (fun i =>
      (⟨v, i⟩ : Σ w : φ.UsedVariable, Fin (φ.ringSize w))))
  let process (p : φ.LocalTurnCandidate) :=
    if φ.NumberedCostPresent (φ.numberedTurnCandidate p)
    then some (value (φ.numberedTurnCandidate p)) else none
  change (junctions.flatMap fun j => portPairs.map (fun p => (j, p))).filterMap process = _
  rw [List.filterMap_flatMap]
  unfold junctions numberedLocalCostRows
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro v _
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [List.filterMap_map]
  unfold localCostRows
  apply List.filterMap_congr
  intro p _
  exact φ.numberedCandidate_eq_localCostRow v i p.1 p.2

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
