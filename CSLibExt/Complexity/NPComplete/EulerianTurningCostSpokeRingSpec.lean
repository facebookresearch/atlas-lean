/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSpokeRingMachine
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSpokeLabelSpec

/-!
# The ring spoke scan visits the exact ordered complement

The machine visits original cyclic pairs `2*i,2*i+1`, independent of the folded terminal
labels. The membership test removes precisely the clause's port slots. Therefore the remaining
labels appear in the graph's apex-port order, first within each ring, then across rings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open MetaMathlibExt.TM2Program

/-- The even/odd visit order is exactly the original slot interval without repetition. -/
theorem cyclicPairSlots (m : ℕ) : (List.range m).flatMap (fun i => [2 * i, 2 * i + 1]) =
    List.range (2 * m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [List.range_succ, List.flatMap_append, ih, h, List.range_succ, List.range_succ]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rfl

/-- The actual even/odd visits retain the same labels as scanning the cyclic interval directly. -/
theorem spokeRingFree_eq (rows : List (List Bool)) (base m : ℕ) :
    spokeRingFree rows base m m = ((List.range (2 * m)).map
      (fun s => terminalLabel base m s (s % 2 == 0))).filter
        (fun v => decide (cnt true v ∉ rows)) := by
  rw [← cyclicPairSlots m, List.map_flatMap, List.filter_flatMap]
  unfold spokeRingFree
  apply List.flatMap_congr
  intro i _
  have h₀ : (2 * i % 2 == 0) = true := by simp
  have h₁ : ((2 * i + 1) % 2 == 0) = false := by
    have h : (2 * i + 1) % 2 = 1 := by omega
    rw [h]; decide
  simp only [spokePairFree, spokePairLabels, List.map_cons, List.map_nil, h₀, h₁]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open MetaMathlibExt.TM2Program Machine

variable {n : ℕ} (φ : TriangleFormula n)

/-- The ordered labels selected by the graph's slot complement for a single ring. -/
def numberedRingSpokeLabels (v : φ.UsedVariable) : List ℕ :=
  (φ.apexSlots v).map (fun s => φ.slotLabel ⟨v, s⟩)

/-- The generated local label list matches the given ring's apex slots exactly. -/
theorem spokeRingFree_numbered_eq (v : φ.UsedVariable) :
    spokeRingFree φ.clauseTerminalPayloads (3 * φ.ringJunctionOffset v)
      (φ.ringSize v) (φ.ringSize v) = φ.numberedRingSpokeLabels v := by
  let m := 4 * φ.occurrenceCount v + 2
  let f (s : Fin m) := φ.slotLabel ⟨v, s⟩
  have hr : (List.finRange m).map Fin.val = List.range m := by
    apply List.ext_getElem
    · simp
    · intro i _ _; simp
  rw [spokeRingFree_eq, ← φ.ringSize_slots_eq v, ← hr, List.map_map]
  have hMap : (List.finRange m).map ((fun s => terminalLabel (3 * φ.ringJunctionOffset v)
      (φ.ringSize v) s (s % 2 == 0)) ∘ Fin.val) = (List.finRange m).map f := by
    apply List.map_congr_left
    intro s _
    exact (φ.terminalVertex_numbering ⟨v, s⟩).symm
  rw [hMap]
  change ((List.finRange m).map f).filter
      (fun a => decide (cnt true a ∉ φ.clauseTerminalPayloads)) = (φ.apexSlots v).map f
  unfold apexSlots
  have hfilter (xs : List (Fin m)) :
      (xs.map f).filter (fun a => decide (cnt true a ∉ φ.clauseTerminalPayloads)) =
        (xs.filter (fun s => !(φ.clauseSlots v).contains s)).map f := by
    induction xs with
    | nil => rfl
    | cons s xs ih =>
      have hmem : cnt true (f s) ∈ φ.clauseTerminalPayloads ↔ s ∈ φ.clauseSlots v :=
        φ.slotLabel_mem_clauseTerminalPayloads v s
      by_cases h : s ∈ φ.clauseSlots v
      · have ht := hmem.mpr h
        have hr₀ : decide (cnt true (f s) ∉ φ.clauseTerminalPayloads) = false := by simp [ht]
        have hr₁ : (!(φ.clauseSlots v).contains s) = false := by simp [h]
        simp only [List.map_cons, List.filter_cons, hr₀, hr₁, Bool.false_eq_true, ite_false, ih]
      · have ht := hmem.not.mpr h
        have hr₀ : decide (cnt true (f s) ∉ φ.clauseTerminalPayloads) = true := by simp [ht]
        have hr₁ : (!(φ.clauseSlots v).contains s) = true := by simp [h]
        simp only [List.map_cons, List.filter_cons, hr₀, hr₁, ite_true, ih]
  exact hfilter (List.finRange m)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
