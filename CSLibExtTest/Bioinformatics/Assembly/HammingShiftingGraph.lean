/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.HammingShiftingGraph
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for Hamming-shifting graphs and minimizer detection

The words `0123` and `1230` agree on the entire overlap at shift one, but nowhere at shift zero.
The probability examples distinguish equal round probabilities, a strict improvement, and a
round that detects with certainty.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.HammingShiftingGraph

private def leftRead (i : Fin 4) : Fin 4 := i
private def rightRead (i : Fin 4) : Fin 4 := i + 1

example : overlapMismatches leftRead rightRead 1 = 0 ∧
    overlapMismatches leftRead rightRead (-1) = 3 := by decide

example : shiftDist leftRead rightRead 4 = 4 ∧ shiftDist leftRead rightRead (-4) = 4 := by decide

example : mismatchingDist leftRead rightRead = 1 ∧ hammingDist leftRead rightRead = 4 := by decide

example : mismatchingDist leftRead rightRead < hammingDist leftRead rightRead := by decide

example (a b : Fin 0 → Bool) : mismatchingDist a b = 0 := by
  exact mismatchingDist_eq_zero.mpr (Subsingleton.elim _ _)

example : compressionWeight 2 1 = 7 := by decide

private def reads : Set (Fin 4 → Fin 4) := {leftRead, rightRead}
private def a : reads := ⟨leftRead, by simp [reads]⟩
private def b : reads := ⟨rightRead, by simp [reads]⟩

private theorem strictEdge : (hammingShiftingGraph 1 reads).Adj a b ∧
    ¬(hammingGraph 1 reads).Adj a b := by
  have hne : leftRead ≠ rightRead := by decide
  refine ⟨⟨fun h ↦ hne (congrArg Subtype.val h), ?_⟩, fun h ↦ ?_⟩
  · change mismatchingDist leftRead rightRead ≤ 1
    decide
  · exact (by decide : ¬hammingDist leftRead rightRead ≤ 1) h.2

example : hammingGraph 1 reads < hammingShiftingGraph 1 reads :=
  lt_of_le_not_ge (hammingGraph_le_hammingShiftingGraph 1 reads) fun h ↦
    strictEdge.2 (h strictEdge.1)

-- Count actual unequal aligned windows, not just the number of mismatching bases.
private def disrupted {L : ℕ} (r₁ r₂ : Fin L → Bool) (k : ℕ) : ℕ :=
  hammingDist (fun i : Fin (L + 1 - k) ↦ fun j : Fin k ↦ r₁ ⟨i.val + j.val, by omega⟩)
    (fun i j ↦ r₂ ⟨i.val + j.val, by omega⟩)

-- Two differing one-letter windows become just one differing two-letter window.
example : disrupted (L := 2) (fun _ ↦ false) (fun _ ↦ true) 1 = 2 ∧
    disrupted (L := 2) (fun _ ↦ false) (fun _ ↦ true) 2 = 1 := by decide

example : minimizerShareProb 7 3 1 2 = 4 / 25 ∧ minimizerShareProb 7 2 1 1 = 4 / 9 := by
  norm_num [minimizerShareProb]

example : minimizerShareProb 7 3 1 2 ≤ minimizerShareProb 7 2 1 1 :=
  minimizerShareProb_antitone (by decide) (by decide) (by decide) (by decide)

example : minimizerShareProb 4 4 0 0 = 1 ∧ minimizerShareProb 4 4 0 1 = 0 := by
  norm_num [minimizerShareProb]

example : multiMinimizerDetectProb (fun _ : Fin 2 ↦ (1 : ℝ) / 4) = 1 - (1 - 1 / 4) ^ 2 :=
  (multiMinimizerDetectProb_eq_iff _ (by intro i; norm_num) 0 (by simp)).2 (by simp)

example : multiMinimizerDetectProb (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := by
  norm_num [multiMinimizerDetectProb]

private noncomputable def twoRounds (i : Fin 2) : ℝ := if i = 0 then 1 / 4 else 1 / 2

example : multiMinimizerDetectProb twoRounds = 5 / 8 := by
  norm_num [multiMinimizerDetectProb, Fin.prod_univ_two, twoRounds]

example : 1 - (1 - twoRounds 0) ^ 2 < multiMinimizerDetectProb twoRounds := by
  apply multiMinimizerDetectProb_strict
  · intro i
    by_cases h : i = 0 <;> norm_num [twoRounds, h, Set.mem_Icc]
  · intro i
    by_cases h : i = 0 <;> norm_num [twoRounds, h]
  · exact ⟨1, by norm_num [twoRounds]⟩

example : 1 - (1 - (1 : ℝ) / 4) ^ 2 <
    multiMinimizerDetectProb (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) / 4 else 1) := by
  norm_num [multiMinimizerDetectProb, Fin.prod_univ_two]

example (p : Fin 20 → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) (j : Fin 20)
    (hj : ∀ i, p j ≤ p i) (h : p j = 3 / 20) : 961 / 1000 < multiMinimizerDetectProb p := by
  have hbound := multiMinimizerDetectProb_lower_bound p hp j hj
  rw [h] at hbound
  exact numerical_detection_bound.trans_le hbound

end Cslib.Bioinformatics.Assembly.HammingShiftingGraph
