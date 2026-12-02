/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Assembly.HammingShiftingGraph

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

example : compressionWeight leftRead rightRead 1 = 1 := by decide

example : compressionWeight leftRead rightRead 0 = 12 := by decide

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

-- All aligned windows differ, but there are fewer possible starts at the larger length.
example : overlapDifferingKMers (L := 2) (fun _ ↦ false) (fun _ ↦ true) 0 1 = 2 ∧
    overlapDifferingKMers (L := 2) (fun _ ↦ false) (fun _ ↦ true) 0 2 = 1 := by decide

example : overlapAgreeingKMers leftRead rightRead 1 2 = 2 ∧
    overlapAgreeingKMers rightRead leftRead (-1) 3 = 1 ∧
    overlapAgreeingKMers leftRead rightRead (-1) 2 = 0 := by decide

example : overlapAgreeingKMers leftRead rightRead 1 4 = 0 ∧
    overlapDifferingKMers leftRead rightRead 1 4 = 0 := by decide

-- A mismatch splits three agreeing positions into two runs; only one adjacent pair survives.
example : overlapAgreeingKMers (L := 4) (fun _ ↦ false) (fun i ↦ decide (i = 1)) 0 1 = 3 ∧
    overlapAgreeingKMers (L := 4) (fun _ ↦ false) (fun i ↦ decide (i = 1)) 0 2 = 1 := by decide

example : minimizerShareProb 7 3 1 2 = 4 / 25 ∧ minimizerShareProb 7 2 1 1 = 4 / 9 := by
  norm_num [minimizerShareProb]

example : minimizerShareProb 7 3 1 2 ≤ minimizerShareProb 7 2 1 1 :=
  minimizerShareProb_antitone (by decide) (by decide) (by decide) (by decide)

example : readMinimizerShareProb leftRead rightRead 1 2 = 4 / 9 := by
  rw [readMinimizerShareProb_eq _ _ _ (by decide) (by decide)]
  norm_num [show overlapAgreeingKMers leftRead rightRead 1 2 = 2 by decide]

example : minimizerShareProb 4 5 3 2 = 0 := by norm_num [minimizerShareProb]

-- The raw real formula need not be a probability outside its overlap domain.
example : readMinimizerShareProb leftRead rightRead 3 2 = 0 ∧
    readMinimizerShareProb leftRead rightRead 3 4 = 4 := by
  norm_num [readMinimizerShareProb, minimizerShareProb,
    show overlapDifferingKMers leftRead rightRead 3 2 = 0 by decide,
    show overlapDifferingKMers leftRead rightRead 3 4 = 0 by decide]

example : minimizerShareProb 4 4 0 0 = 1 ∧ minimizerShareProb 4 4 0 1 = 0 := by
  norm_num [minimizerShareProb]

example : multiMinimizerDetectProb (fun _ : Fin 2 ↦ (1 : ℝ) / 4) = 1 - (1 - 1 / 4) ^ 2 :=
  (multiMinimizerDetectProb_eq_iff _ (by intro i; norm_num) 0 (by simp)).2 (by simp)

example : multiMinimizerDetectProb (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := by
  norm_num [multiMinimizerDetectProb]

private noncomputable def twoRounds (i : Fin 2) : ℝ := if i = 0 then 1 / 4 else 1 / 2

example : multiMinimizerDetectProb twoRounds = 5 / 8 := by
  norm_num [multiMinimizerDetectProb, Finset.univ_fin2,
    Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), twoRounds]

example : 1 - (1 - twoRounds 0) ^ 2 < multiMinimizerDetectProb twoRounds := by
  apply multiMinimizerDetectProb_strict
  · intro i
    by_cases h : i = 0 <;> norm_num [twoRounds, h, Set.mem_Icc]
  · intro i
    by_cases h : i = 0 <;> norm_num [twoRounds, h]
  · exact ⟨1, by norm_num [twoRounds]⟩

example : 1 - (1 - (1 : ℝ) / 4) ^ 2 <
    multiMinimizerDetectProb (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) / 4 else 1) := by
  norm_num [multiMinimizerDetectProb, Finset.univ_fin2,
    Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]

-- A one-round family is automatically independent. Its union is the original event, with any
-- measurable probability (not just probability zero or one).
open MeasureTheory ProbabilityTheory in
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Set Ω) (hB : MeasurableSet B) : μ B =
      ENNReal.ofReal (multiMinimizerDetectProb (fun _ : Fin 1 ↦ μ.real B)) := by
  have hi : iIndepSet (fun _ : Fin 1 ↦ B) μ :=
    (iIndepSet_iff_iIndepSets_singleton (fun _ ↦ hB)).2 iIndepSets.of_subsingleton
  simpa only [Set.iUnion_const] using measure_iUnion_eq_multiMinimizerDetectProb (fun _ ↦ hB) hi

-- The second of two rounds simultaneously maximizes length (3 versus 2) and disruption (2 vs 1).
example : 1 - (1 - minimizerShareProb 7 3 1 2) ^ 2 ≤
    multiMinimizerDetectProb (fun i : Fin 2 ↦ minimizerShareProb 7 (2 + i.val) 1 (1 + i.val)) :=
  multiMinimizerDetectProb_lower_bound_of_max_k_t (k := fun i : Fin 2 ↦ 2 + i.val)
    (t := fun i ↦ 1 + i.val) 1 (by decide) (by decide) (by decide) (by decide)

-- With actual reads, only the window lengths need to be ordered.
example : 1 - (1 - readMinimizerShareProb leftRead rightRead 1 3) ^ 2 ≤
    multiMinimizerDetectProb (fun i : Fin 2 ↦ readMinimizerShareProb leftRead rightRead 1
      (2 + i.val)) :=
  multiMinimizerDetectProb_lower_bound_of_max_k leftRead rightRead 1
    (k := fun i : Fin 2 ↦ 2 + i.val) 1 (by decide) (by decide)

example (p : Fin 20 → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) (j : Fin 20)
    (hj : ∀ i, p j ≤ p i) (h : p j = 3 / 20) : 961 / 1000 < multiMinimizerDetectProb p := by
  have hbound := multiMinimizerDetectProb_lower_bound p hp j hj
  rw [h] at hbound
  exact numerical_detection_bound.trans_le hbound

end Cslib.Bioinformatics.Assembly.HammingShiftingGraph
