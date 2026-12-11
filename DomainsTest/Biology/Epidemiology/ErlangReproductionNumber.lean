/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ErlangReproductionNumber

/-!
# Tests for Erlang reproduction-number conversion

`DomainsTest.Biology.Epidemiology.ErlangReproductionNumber` exercises the renewal theorem at
positive rates with two latent and infectious stages, its one-stage SEIR specialization, both
limits, both monotonicity conclusions, generation-law normalization, and doubling time.
-/

open Filter MeasureTheory Set
open scoped Topology
open MathlibExt.Biology.Epidemiology
open WantedExt.Biology.ErlangReproductionNumberWanted

namespace DomainsTest.Biology.ErlangReproductionNumber

example : erlangGrowthConversion 2 2 1 1 1 = 81 / 20 := by
  norm_num [erlangGrowthConversion]

example : erlangGrowthConversion 1 1 1 1 1 = 4 := by
  norm_num [erlangGrowthConversion]

example (h : (81 / 20 : ℝ) * (∫ a in Ici (0 : ℝ),
    Real.exp (-1 * a) * infectiousProbability 2 2 1 1 a) = 1) :
    let g : Measure ℝ := volume.withDensity
      (fun a => ENNReal.ofReal (infectiousProbability 2 2 1 1 a))
    IntegrableOn (infectiousProbability 2 2 1 1) (Ici 0) ∧
      (∫ a in Ici (0 : ℝ), (81 / 20 : ℝ) * infectiousProbability 2 2 1 1 a) = 81 / 20 ∧
      IsProbabilityMeasure g ∧ Integrable (fun a => Real.exp (-1 * a)) g ∧
      EulerLotka.reproductionNumber g 1 = 81 / 20 ∧
      Tendsto (fun mn : ℕ × ℕ => erlangGrowthConversion mn.1 mn.2 1 1 1)
        (atTop ×ˢ atTop) (𝓝 (Real.exp 1 / (1 - Real.exp (-1)))) ∧
      Tendsto (fun s : ℝ => erlangGrowthConversion 2 1 s 1 1) atTop (𝓝 2) ∧
      StrictMonoOn (fun k : ℕ => (1 + (1 : ℝ) / k) ^ k) (Ici 1) ∧
      StrictMonoOn (fun k : ℕ => erlangGrowthConversion k 2 1 1 1) (Ici 1) ∧
      erlangGrowthConversion 1 2 1 1 1 < erlangGrowthConversion 2 2 1 1 1 ∧
      0 < Real.log 2 ∧ Real.exp (Real.log 2) = 2 := by
  obtain ⟨hi, hmean, hprob, hkernel, hR, _, _, hfixed, hnolat, hmono, hconvmono, htd, hexp⟩ :=
    reproductionNumber_erlang 2 2 (81 / 20) 1 1 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  have hinc := hconvmono (show 1 ∈ Ici (1 : ℕ) by norm_num)
    (show 2 ∈ Ici (1 : ℕ) by norm_num) (by norm_num : (1 : ℕ) < 2)
  refine ⟨hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hconvmono, hinc, ?_, ?_⟩
  · simpa only [div_one] using hmean
  · simpa only [one_mul] using hprob
  · simpa only [one_mul] using hkernel
  · simpa only [one_mul, div_one] using hR
  · simpa only [div_one, one_mul] using hfixed
  · simpa only [div_one, one_add_one_eq_two] using hnolat
  · simpa only [mul_one] using hmono
  · simpa only [div_one] using htd
  · simpa only [div_one, one_mul] using hexp

example (h : (4 : ℝ) * (∫ a in Ici (0 : ℝ),
    Real.exp (-1 * a) * infectiousProbability 1 1 1 1 a) = 1) :
    (1 + (1 : ℝ) / 1) * (1 + (1 : ℝ) / 1) = 4 ∧
      NextGenerationMatrix.R0 !![0, (4 : ℝ); 0, 0] !![1, (0 : ℝ); -1, 1] = 4 := by
  have ht := reproductionNumber_erlang 1 1 4 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  obtain ⟨hformula, hmatrix⟩ := ht.2.2.2.2.2.2.1 rfl rfl
  exact ⟨by simpa only [div_one] using hformula.symm,
    by simpa only [div_one] using hmatrix⟩

end DomainsTest.Biology.ErlangReproductionNumber
