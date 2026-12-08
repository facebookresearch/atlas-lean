/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.MetagenomicGapCensus
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for the gap census of a target genome

Three reads with labels `(target, other, target)` starting at `0`, `1/10` and `1/2`, of length
`1/4`, exercise the target reads and the target gap count: both target reads are followed by a
gap among the target reads, although the non-target read starts inside the window of the first
one; with no target read the gap count is `0`. The label law is checked on a three-read labelling
with abundance `1/4`, and the read-sample law on a product event, both computed from the product
measures; the gap census, the probabilities for specified reads and of complete coverage, and the
reduction at `p = 1` are instantiated on small cases.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory ProbabilityTheory.RandomCircleArcs
open Domains.Biology.ComputationalBiology.MetagenomicGapCensus

namespace DomainsTest.Biology.ComputationalBiology.MetagenomicGapCensus

/-- **Labels of the three test reads.** Reads `0` and `2` come from the target. -/
def b3 : Fin 3 → Bool := ![true, false, true]

/-- **Starting points of the three test reads.** The reads start at `0`, `1/10` and `1/2`. -/
noncomputable def x3 : Fin 3 → ℝ := ![0, 1 / 10, 1 / 2]

/-- **Abundance one quarter.** The target abundance `1/4` as a point of the unit interval. -/
noncomputable def pQuarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The target reads of the labels `(target, other, target)` are reads `0` and `2`. -/
example : targetReads b3 = {0, 2} := by decide

/-- Both target reads are followed by a gap among the target reads, and the non-target read is
not counted, so the target gap count is `2`. -/
example : targetGapCount (1 / 4) b3 x3 = 2 := by
  have hT : targetReads b3 = {0, 2} := by decide
  have h0 : IsGapAfter (1 / 4) (targetReads b3) x3 0 := by
    rw [hT]
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> norm_num [x3, Int.fract]
  have h2 : IsGapAfter (1 / 4) (targetReads b3) x3 2 := by
    rw [hT]
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> norm_num [x3, Int.fract]
  have : {i | b3 i = true ∧ IsGapAfter (1 / 4) (targetReads b3) x3 i} =
      ({0, 2} : Set (Fin 3)) := by
    ext i
    fin_cases i
    · exact iff_of_true ⟨rfl, h0⟩ (by simp)
    · exact iff_of_false (fun h => by simp [b3] at h) (by simp)
    · exact iff_of_true ⟨rfl, h2⟩ (by simp)
  rw [targetGapCount, this, Set.ncard_pair (by decide)]

/-- With no target read the target gap count is `0`. -/
example : targetGapCount (1 / 4) (fun _ : Fin 2 => false) ![0, 1 / 2] = 0 := by
  simp [targetGapCount]

/-- All reads would close the first target read's gap: the non-target read starts `1/10` after
it, so the target reads, not all reads, decide the gaps. -/
example : ¬ IsGapAfter (1 / 4) Finset.univ x3 0 := by
  intro h
  have := h 1 (Finset.mem_univ _)
  norm_num [x3, Int.fract] at this

/-- The non-target read is followed by a gap among the target reads, yet it is not a target read,
so it is not counted. -/
example : IsGapAfter (1 / 4) (targetReads b3) x3 1 ∧ b3 1 = false := by
  refine ⟨?_, rfl⟩
  rw [show targetReads b3 = {0, 2} by decide]
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl <;> norm_num [x3, Int.fract]

/-- With abundance `1/4`, the labelling (target, target, other) has probability
`1/4 · 1/4 · 3/4`. -/
example : (labelLaw 3 pQuarter).real {![true, true, false]} = 1 / 4 * (1 / 4) * (3 / 4) := by
  rw [labelLaw, ← Set.univ_pi_singleton, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
    Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [← measureReal_def, ← measureReal_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp)
      (by simp),
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp)
      (by simp)]
  simp [pQuarter]
  norm_num

/-- A read sample with one read: the read is a target read starting in `[0, 1/2)` with
probability `1/4 · 1/2`. -/
example : (readLaw 1 pQuarter).real ({fun _ => true} ×ˢ Set.univ.pi fun _ => Iio (1 / 2)) =
    1 / 4 * (1 / 2) := by
  rw [measureReal_def, readLaw, Measure.prod_prod, ENNReal.toReal_mul, labelLaw,
    ← Set.univ_pi_singleton, Measure.pi_pi, startLaw, Measure.pi_pi,
    ENNReal.toReal_prod, ENNReal.toReal_prod, Fin.prod_univ_one, Fin.prod_univ_one,
    ← measureReal_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp)
      (by simp),
    Measure.restrict_apply measurableSet_Iio]
  have : Iio (1 / 2 : ℝ) ∩ Ico 0 1 = Ico 0 (1 / 2) := by
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Ico]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, by linarith⟩
  rw [this, Real.volume_Ico]
  simp [pQuarter]

/-- The gap census for two reads of length `1/3` and abundance `1/4`: both reads are target
reads followed by a gap with probability `1/16 · 1/3`. -/
example : (readLaw 2 pQuarter).real {ω | targetGapCount (1 / 3) ω.1 ω.2 = 2} =
    1 / 16 * (1 / 3) := by
  rw [measureReal_targetGapCount_eq pQuarter (by norm_num) (by norm_num)]
  norm_num [pQuarter]

/-- The gap census for two reads of length `1/3` and abundance `1/4`: exactly one gap with
probability `5/12`. -/
example : (readLaw 2 pQuarter).real {ω | targetGapCount (1 / 3) ω.1 ω.2 = 1} = 5 / 12 := by
  rw [measureReal_targetGapCount_eq pQuarter (by norm_num) (by norm_num)]
  norm_num [pQuarter, show Finset.Icc 1 2 = {1, 2} by decide]

/-- One read of length `1/2` never covers the target: the complete-coverage probability is `0`. -/
example : (readLaw 1 pQuarter).real
    {ω | (∃ i, ω.1 i = true) ∧ CoversCircle (1 / 2) (targetReads ω.1) ω.2} = 0 := by
  rw [measureReal_targetCovered_eq pQuarter (by norm_num) (by norm_num), Finset.Icc_self,
    Finset.sum_singleton, measureReal_targetGapCount_eq pQuarter (by norm_num) (by norm_num)]
  norm_num [pQuarter]

/-- One specified read of length `1/3` among two is a target read followed by a gap with
probability `1/4 · (1 - (1/4)(1/3))`. -/
example : (readLaw 2 pQuarter).real
    {ω | ∀ i ∈ ({0} : Finset (Fin 2)), ω.1 i = true ∧ IsGapAfter (1 / 3) (targetReads ω.1) ω.2 i} =
      1 / 4 * (1 - 1 / 4 * (1 / 3)) := by
  rw [measureReal_setOf_forall_targetGap pQuarter (by norm_num)]
  norm_num [pQuarter]

/-- For a pure target the gap census is Stevens' law. -/
example (g : ℕ) : (readLaw 3 1).real {ω | targetGapCount (1 / 4) ω.1 ω.2 = g} =
    (startLaw (Fin 3)).real {x | gapCount (1 / 4) x = g} :=
  measureReal_targetGapCount_one (by norm_num) (by norm_num) (by norm_num) g

end DomainsTest.Biology.ComputationalBiology.MetagenomicGapCensus

end
