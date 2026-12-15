/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCostListMachine
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCostOrderSpec
import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingListSpec

/-!
# The sparse cost emitter writes the exact target cost table

The consecutive ring offsets, cyclic predecessor, and fixed port order agree with the
numbered reduction. The cost table uses the increasing edge orientation and preserves all
individual edge labels, including rails of the same parallel group.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open Machine

variable {n : ℕ} (φ : TriangleFormula n)

private theorem ringCostRows_numbered (v : φ.UsedVariable) :
    ringCostRows (3 * φ.ringJunctionOffset v) (5 * φ.ringJunctionOffset v) (φ.ringSize v) =
      (List.finRange (φ.ringSize v)).flatMap fun i =>
        localCostRows (3 * φ.ringJunctionOffset v + i.val) (φ.numberedCostPortBases v i) := by
  have hr (m : ℕ) : (List.finRange m).map Fin.val = List.range m := by
    apply List.ext_getElem
    · simp
    · intro i _ _; simp
  unfold ringCostRows
  rw [← hr, List.flatMap_map]
  rfl

private theorem allRingCosts_suffix (pre rest : List φ.UsedVariable)
    (h : φ.usedVariables = pre ++ rest) :
    allRingCosts (3 * (pre.map φ.ringSize).sum) (5 * (pre.map φ.ringSize).sum)
      (rest.map φ.ringSize) = rest.flatMap fun v =>
        (List.finRange (φ.ringSize v)).flatMap fun i =>
          localCostRows (3 * φ.ringJunctionOffset v + i.val) (φ.numberedCostPortBases v i) := by
  induction rest generalizing pre with
  | nil => rfl
  | cons v vs ih =>
    have hPrefix : φ.usedVariables = (pre ++ [v]) ++ vs := by simpa using h
    have hTail := ih (pre ++ [v]) hPrefix
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, Nat.add_zero, Nat.mul_add] at hTail
    simp only [List.map_cons, allRingCosts, List.flatMap_cons, hTail]
    rw [← φ.ringOffset_append pre vs v h, φ.ringCostRows_numbered]

-- The sweep emits the numbered reduction's exact cost rows, not a permutation of them.
theorem allRingCosts_eq_numbered :
    allRingCosts 0 0 (φ.usedVariables.map φ.ringSize) = φ.numberedReduction.costRows := by
  rw [φ.numberedReduction_costRows_eq]
  have h := φ.allRingCosts_suffix [] φ.usedVariables rfl
  simpa only [List.map_nil, List.sum_nil, Nat.mul_zero, numberedLocalCostRows] using h

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords ClausePreparation

variable {K : Type} [DecidableEq K]

-- The complete actual cost word is written while preserving every other phase's live registers.
theorem emitAllCostRows_run (l : Fin 20 ↪ K) (S : Store K) {n : ℕ} (φ : TriangleFormula n)
    (N W : ℕ) (hN : 5 * (φ.usedVariables.map φ.ringSize).sum ≤ N)
    (hr : CostListReady l S 0 0 (φ.usedVariables.map φ.ringSize) W) :
    ∃ T, Works (emitCostList l) ((φ.usedVariables.length + 1) * costListStepBound N W) S
        (some ((), T)) ∧ T (l 19) = [] ∧
      T (l 11) = (bitEncode φ.numberedReduction.costRows).reverse ++ S (l 11) ∧
      (∀ k, CostListOutside l k → T k = S k) := by
  obtain ⟨T, hRun, hEnd, hRows, hFrame⟩ :=
    emitCostList_run l S 0 0 N W _ hr (by omega) (by omega)
  refine ⟨T, ?_, hEnd, ?_, hFrame⟩
  · simpa only [List.length_map] using hRun
  · simpa only [φ.allRingCosts_eq_numbered] using hRows

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
