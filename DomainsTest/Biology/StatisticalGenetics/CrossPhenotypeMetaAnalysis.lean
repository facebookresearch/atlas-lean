/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.CrossPhenotypeMetaAnalysis
import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
# Tests for the cross-phenotype meta-analysis statistic

The sample with every `p_k = e⁻¹` has `S = n`, so its estimated rate is one and CPMA vanishes. The
sample with every `p_k = e⁻²` on three phenotypes has `S = 6 > 3`, so the theorem gives a rate below
one at which the log-likelihood is at least its value at rate one. Under the null, the theorem's law
of `-log p_k` gives mean one.
-/

open MeasureTheory ProbabilityTheory Set
open WantedExt.Biology.CPMAWanted

namespace DomainsTest.Biology.StatisticalGenetics.CrossPhenotypeMetaAnalysis

-- The null-expected sample `p_k = e⁻¹` has `S = n`, rate one and CPMA zero.
example : statistic (fun _ : Fin 3 => Real.exp (-1)) = 0 := by
  simp [statistic, estimatedRate, negLogSum, Real.log_exp]

-- An excess of small p-values, `S = 6 > 3 = n`, gives a rate below one at which the
-- log-likelihood is at least its value at rate one.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : ℕ → Ω → ℝ) (hind : iIndepFun p P)
    (hnull : ∀ k, pdf.IsUniform (p k) (Ioc (0 : ℝ) 1) P) :
    estimatedRate (fun _ : Fin 3 => Real.exp (-2)) < 1 ∧
      logLikelihood (fun _ : Fin 3 => Real.exp (-2)) 1 ≤
        logLikelihood (fun _ : Fin 3 => Real.exp (-2))
          (estimatedRate fun _ : Fin 3 => Real.exp (-2)) := by
  have hS : negLogSum (fun _ : Fin 3 => Real.exp (-2)) = 6 := by
    simp [negLogSum, Real.log_exp]
    norm_num
  obtain ⟨-, hmax, -, hlt⟩ := (cpma_null_limit P p hind hnull).2.1 3 (fun _ => Real.exp (-2))
    (by norm_num) (fun _ => ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by norm_num)⟩)
    (by rw [hS]; norm_num)
  exact ⟨hlt.mpr (by rw [hS]; norm_num), isMaxOn_iff.mp hmax 1 (by norm_num)⟩

-- Under the null, each `-log p_k` has mean one.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : ℕ → Ω → ℝ) (hind : iIndepFun p P)
    (hnull : ∀ k, pdf.IsUniform (p k) (Ioc (0 : ℝ) 1) P) (k : ℕ) :
    P[fun ω => -Real.log (p k ω)] = 1 := by
  rw [((cpma_null_limit P p hind hnull).1.2 k).integral_eq_inv_of_expMeasure one_pos, inv_one]

end DomainsTest.Biology.StatisticalGenetics.CrossPhenotypeMetaAnalysis
