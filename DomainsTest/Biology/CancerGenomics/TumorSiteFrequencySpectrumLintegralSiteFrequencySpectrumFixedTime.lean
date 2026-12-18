/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrumLintegralSiteFrequencySpectrumFixedTime

/-! # Tests for the expected fixed-time spectrum of the whole tumour -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum
open Domains.Biology.CancerGenomics.BirthDeathTumourTree (Survives)
open WantedExt.Biology.CancerGenomics.TumorSiteFrequencySpectrumWanted
  (lintegral_siteFrequencySpectrum_fixedTime)

namespace DomainsTest.Biology.CancerGenomics.TumorSiteFrequencySpectrumLintegralSiteFrequencySpectrumFixedTime

/-- Pure birth: division rate `1`, death rate `0`. -/
noncomputable def pureBirth : BirthDeathParams := ⟨1, 0, le_rfl, one_pos⟩

lemma extinctionProb_pureBirth : pureBirth.extinctionProb = 0 := by
  simp [BirthDeathParams.extinctionProb, pureBirth]

/-- Exactly one new mutation per daughter cell: the mean is `1 = w / 2` with `w = 2`. -/
lemma lintegral_dirac_one :
    ∫⁻ n, (n : ℝ≥0∞) ∂(Measure.dirac 1 : Measure ℕ) = ENNReal.ofReal (2 / 2) := by
  rw [lintegral_dirac]
  norm_num

/-- For pure birth with one new mutation per daughter cell, at the time `t_2` at which the expected
size of a surviving tumour is `2`, the expected number of mutations carried by exactly one cell,
given survival, is `2 · 2 · ∫₀^{1/2} (1 - y) dy = 3/2`. -/
example :
    ∫⁻ ω, pureBirth.siteFrequencySpectrum ω (pureBirth.fixedTime 2) 1
        ∂(noiseLaw (Measure.dirac 1))[|Survives 1 pureBirth.divisionRate pureBirth.deathRate
          (pureBirth.fixedTime 2)] =
      ENNReal.ofReal (3 / 2) := by
  rw [lintegral_siteFrequencySpectrum_fixedTime pureBirth _ 2 lintegral_dirac_one (by norm_num)
      le_rfl, extinctionProb_pureBirth, totalSpectrumIntegral_zero,
    skeletonSpectrumIntegral_eq _ le_rfl]
  norm_num

/-- With death rate `0`, the conditioned spectrum is `w N` times the skeleton integral of
eq. (12), for every mutation law of mean `w / 2`. -/
example (μ : Measure ℕ) [IsProbabilityMeasure μ] (w : ℝ)
    (hμ : ∫⁻ n, (n : ℝ≥0∞) ∂μ = ENNReal.ofReal (w / 2)) {N j : ℕ} (hN : 1 ≤ N) (hj : 1 ≤ j) :
    ∫⁻ ω, pureBirth.siteFrequencySpectrum ω (pureBirth.fixedTime N) j
        ∂(noiseLaw μ)[|Survives 1 pureBirth.divisionRate pureBirth.deathRate
          (pureBirth.fixedTime N)] =
      ENNReal.ofReal (w * N * skeletonSpectrumIntegral N j) := by
  rw [lintegral_siteFrequencySpectrum_fixedTime pureBirth μ w hμ hN hj, extinctionProb_pureBirth,
    totalSpectrumIntegral_zero]

end DomainsTest.Biology.CancerGenomics.TumorSiteFrequencySpectrumLintegralSiteFrequencySpectrumFixedTime
