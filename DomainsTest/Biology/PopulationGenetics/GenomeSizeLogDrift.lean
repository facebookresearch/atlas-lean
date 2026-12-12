/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.GenomeSizeLogDrift
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic

/-!
# Tests for the logarithmic drift of genome size

* A large deletion from size `2` ends at `0` or `1`, both of log `0`, so its expected change of the
  log size is `-log 2`; a duplication from size `1` ends at `2`, a change of `log 2`.
* From size `0`, a duplication or a large deletion stays at `0`.
* With small insertions and deletions of one base, and duplications twice as frequent as large
  deletions, the condition `(2 log 2 - 1) μ_dup < μ_ldel` of Lemma 2 holds, so Lemma 2 applies.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open Domains.Biology.PopulationGenetics.GenomeSizeLogDrift

namespace DomainsTest.Biology.PopulationGenetics.GenomeSizeLogDrift

/-- A large deletion from size `2` changes the log size by `-log 2` in expectation. -/
theorem expectedLogChange_largeDeletionLaw_two :
    expectedLogChange (largeDeletionLaw 2) 2 = -Real.log 2 := by
  simp only [expectedLogChange, largeDeletionLaw, OfNat.ofNat_ne_zero, ↓reduceIte]
  rw [integral_smul_measure, integral_finsetSum_measure fun k _ => integrable_dirac (by simp)]
  simp [Finset.sum_range_succ, integral_dirac]

/-- A duplication from size `1` changes the log size by `log 2`. -/
theorem expectedLogChange_duplicationLaw_one :
    expectedLogChange (duplicationLaw 1) 1 = Real.log 2 := by
  simp only [expectedLogChange, duplicationLaw, one_ne_zero, ↓reduceIte]
  rw [integral_smul_measure, integral_finsetSum_measure fun k _ => integrable_dirac (by simp)]
  simp [integral_dirac]

/-- From size `0`, a duplication stays at `0`. -/
example : duplicationLaw 0 = Measure.dirac 0 := by simp [duplicationLaw]

/-- From size `0`, a large deletion stays at `0`. -/
example : largeDeletionLaw 0 = Measure.dirac 0 := by simp [largeDeletionLaw]

/-- A model with small insertions and deletions of one base, and per-base rates `1`, `1`, `2`
and `1` for small insertions, small deletions, duplications and large deletions. -/
def twiceDup : GenomeSizeModel where
  lIns := 1
  lSdel := 1
  insSize := PMF.pure 0
  sdelSize := PMF.pure 0
  insRate := 1
  sdelRate := 1
  dupRate := 2
  ldelRate := 1
  totalRate_pos := by norm_num

/-- The one-mutation kernel is a Markov kernel. -/
example : IsMarkovKernel twiceDup.oneMutationKernel := inferInstance

/-- Duplications twice as frequent as large deletions still satisfy `(2 log 2 - 1) μ_dup < μ_ldel`,
since `2 (2 log 2 - 1) = 4 log 2 - 2 < 1`. -/
theorem twiceDup_condition : (2 * Real.log 2 - 1) * twiceDup.dupRate < twiceDup.ldelRate := by
  have := Real.log_two_lt_d9
  simp only [twiceDup, NNReal.coe_ofNat, NNReal.coe_one]
  linarith

/-- Lemma 2 for this model. -/
example : ∃ δ > 0, ∃ ε' > 0, ∃ s₁ : ℕ,
    (∀ s ≥ s₁, ∫ x, Real.log x ∂(twiceDup.oneMutationKernel s) ≤ Real.log s - δ) ∧
    ∀ s₀ n : ℕ,
      (s₀ ≤ s₁ → ε' ≤ ((twiceDup.oneMutationKernel ^ n) s₀ (Set.Iic s₁)).toReal) ∧
      (s₁ < s₀ → ε' * (1 - Real.log s₀ / (Real.log s₁ + n * δ)) ≤
        ((twiceDup.oneMutationKernel ^ n) s₀ (Set.Iic s₁)).toReal) :=
  twiceDup.exists_logDrift_and_hitting_bound twiceDup_condition

/-- For this model, the expected change of the log size tends to `(2 (2 log 2 - 1) - 1) / 5`, a
negative number by `twiceDup_condition`. -/
example : Filter.Tendsto (fun s : ℕ => expectedLogChange (twiceDup.oneMutationLaw s) s)
    Filter.atTop (nhds ((2 * (2 * Real.log 2 - 1) - 1) / 5)) := by
  have h := twiceDup.tendsto_expectedLogChange_oneMutationLaw
  have h5 : (twiceDup.totalRate : ℝ) = 5 := by
    simp only [twiceDup, GenomeSizeModel.totalRate]
    norm_num
  rw [h5] at h
  simpa [twiceDup, mul_comm] using h

end DomainsTest.Biology.PopulationGenetics.GenomeSizeLogDrift
