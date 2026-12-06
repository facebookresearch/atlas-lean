/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.PhredQuality
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum

/-!
# Tests for Phred quality scores and base-call error probabilities
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal
open Domains.Biology.ComputationalBiology.PhredQuality
open Domains.Biology.StatisticalGenetics.ReadMixtureContamination

/-- Score `20` encodes the error probability `1 / 100`, whose score is `20`. -/
example : phredErrorProb 20 = 1 / 100 ∧ phredScore (1 / 100) = 20 := by
  have h20 : phredErrorProb 20 = 1 / 100 := by
    rw [phredScore_spec.2.1.2.1]
    norm_num
  exact ⟨h20, (phredScore_spec.1.2 20 (1 / 100) (by norm_num) (by norm_num)).2
    (by exact_mod_cast h20.symm)⟩

/-- Ten more points divide the error probability by `10`: score `47` has a tenth of the error
probability of score `37`. -/
example : phredErrorProb 47 = phredErrorProb 37 / 10 := by
  exact_mod_cast phredScore_spec.2.1.2.2.2.2 37

/-- A more accurate call has a higher score: `Q(1 / 100) > Q(1 / 10)`. -/
example : phredScore (1 / 10) < phredScore (1 / 100) :=
  phredScore_spec.2.2.2 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

/-- The Sanger FASTQ character of score `40` is `I`, of code `73`, and that of the highest score
`93` is `~`, of code `126`. -/
example : Char.ofNat (40 + 33) = 'I' ∧ Char.ofNat (93 + 33) = '~' := by decide

/-- The character of the highest score `93` has code `93 + 33 = 126`. -/
example : (Char.ofNat (93 + 33)).toNat = 126 := (phredScore_spec.2.2.1 93 le_rfl).1

/-- The bound `Q ≤ 93` is the end of the printable range: the character of code `94 + 33 = 127`
is not among `!` to `~`. -/
example : ¬Char.ofNat (94 + 33) ≤ '~' := by decide

/-- Non-vacuity: one base call of score `10`, whose error is the outcome `true` of a Bernoulli
trial of parameter `1 / 10`, is correct with probability `1 - 10⁻¹`, of logarithm
`log (1 - 10⁻¹)`. -/
example :
    let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 10, by norm_num, by norm_num⟩
    μ.real {true}ᶜ = 1 - 10 ^ (-1 : ℤ) ∧
      Real.log (μ.real {true}ᶜ) = Real.log (1 - 10 ^ (-1 : ℤ)) := by
  intro μ
  have hμ : μ.real {true} = phredErrorProb 10 := by
    rw [phredScore_spec.2.1.1, bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton _) rfl (by simp)]
    norm_num
  have hind : iIndepSet (fun _ : Unit ↦ ({true} : Set Bool)) μ :=
    (iIndepSet_iff_iIndep _ _).2 iIndep.of_subsingleton
  have h := measureReal_iInter_compl_eq_prod_and_log_eq_sum (Q := fun _ : Unit ↦ 10)
    (fun _ ↦ measurableSet_singleton _) hind (fun _ ↦ hμ)
  simp only [Set.iInter_const, Finset.univ_unique, Finset.prod_singleton, Finset.sum_singleton,
    phredScore_spec.2.1.1] at h
  exact ⟨h.1, h.2 fun _ ↦ by norm_num⟩

/-- The product formula holds for calls indexed by a type of any universe, over a sample space of
any universe. -/
example {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} {Q : ι → ℝ≥0}
    {W : ι → Set Ω} (hW : ∀ i, MeasurableSet (W i)) (hind : iIndepSet W μ)
    (hprob : ∀ i, μ.real (W i) = phredErrorProb (Q i)) :
    μ.real (⋂ i, (W i)ᶜ) = ∏ i, (1 - phredErrorProb (Q i)) :=
  (measureReal_iInter_compl_eq_prod_and_log_eq_sum hW hind hprob).1

/-- A call of score `0` is wrong with probability `1`, so the logarithm of the probability that it
and a call of score `10` are both correct is not the sum of the logarithms of `1 - e(Qᵢ)`
under Lean's convention `Real.log 0 = 0`; hence the hypothesis `0 < Qᵢ`. -/
example : Real.log ((1 - phredErrorProb 0) * (1 - phredErrorProb 10)) ≠
    Real.log (1 - phredErrorProb 0) + Real.log (1 - phredErrorProb 10) := by
  have h0 : phredErrorProb 0 = 1 := by simp [phredErrorProb]
  rw [h0, phredScore_spec.2.1.1, sub_self, zero_mul, Real.log_zero, zero_add]
  have : Real.log (1 - 10 ^ (-1 : ℤ)) < 0 := Real.log_neg (by norm_num) (by norm_num)
  exact this.ne'
