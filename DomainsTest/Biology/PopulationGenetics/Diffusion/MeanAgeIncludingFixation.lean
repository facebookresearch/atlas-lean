/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Diffusion.GeneralDiffusion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public import Domains.Biology.PopulationGenetics.Diffusion.MeanAgeIncludingFixation
import Mathlib.Tactic.NormNum

/-!
# Tests for mean allele age including fixation

These tests use `N_e = 1` and `v = 1/8`, nonconstant affine forcing, and interior
frequencies on both sides of the convolution diagonal. They exercise potential regularity,
the backward equation, both boundary conditions and the age-ratio limit.

Sources: T. Maruyama, "The age of an allele in a finite population", Genetical Research
23 (1974), 137–143, equations (2)–(7) and (12), https://doi.org/10.1017/S0016672300014750;
T. Maruyama and M. Kimura, "Moments for sum of an arbitrary function of gene frequency
along a stochastic path of gene frequency change", PNAS 72 (1975), 1602–1604,
equations (4), (5), (8), (13)–(15) and (17), https://doi.org/10.1073/pnas.72.4.1602.
-/

public section

namespace DomainsTest.Biology.MeanAgeIncludingFixation

open Set Filter MeasureTheory
open WantedExt.Biology.MeanAgeIncludingFixationWanted
open MathlibExt.Biology.PopulationGenetics.Diffusion
open scoped Topology

/-- Affine forcing gives a regular potential with the expected interior generator value
and both specified boundary conditions. -/
theorem affine_forcing :
    IntervalIntegrable (fun z => mutationGreen 1 (1 / 8) (1 / 3) z * (z + 1)) volume 0 1 ∧
    ContinuousOn (mutationPotential 1 (1 / 8) (fun q => q + 1)) (Icc 0 1) ∧
    DifferentiableAt ℝ (mutationPotential 1 (1 / 8) (fun q => q + 1)) (1 / 3) ∧
    DifferentiableAt ℝ (deriv (mutationPotential 1 (1 / 8) (fun q => q + 1))) (1 / 3) ∧
    diffusionGenerator (fun q => -(1 / 8) * q) (mutationVariance 1)
      (mutationPotential 1 (1 / 8) (fun q => q + 1)) (1 / 3) = -(4 / 3) ∧
    mutationPotential 1 (1 / 8) (fun q => q + 1) 0 = 0 ∧
    (∃ d : ℝ, HasDerivWithinAt (mutationPotential 1 (1 / 8) (fun q => q + 1)) d (Icc 0 1) 1 ∧
      Tendsto (deriv (mutationPotential 1 (1 / 8) (fun q => q + 1))) (𝓝[<] 1) (𝓝 d)) := by
  have h := (meanAgeIncludingFixation 1 (1 / 8) (by norm_num) (by norm_num) (by norm_num)).1
    (fun q => q + 1) (continuousOn_id.add continuousOn_const)
  have hp : (1 / 3 : ℝ) ∈ Ioo 0 1 := by norm_num
  refine ⟨h.1 (1 / 3) (Ioo_subset_Icc_self hp), h.2.1,
    (h.2.2.1 (1 / 3) hp).differentiableAt (Ioo_mem_nhds hp.1 hp.2),
    (h.2.2.2.1 (1 / 3) hp).differentiableAt (Ioo_mem_nhds hp.1 hp.2),
    ?_, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  have hg := h.2.2.2.2.1 (1 / 3) hp
  linarith

/-- The convolution is integrable on either side of the diagonal at `x = 2/3`. -/
theorem convolution_both_branches :
    IntervalIntegrable (fun z => mutationGreen 1 (1 / 8) (1 / 3) z *
      mutationGreen 1 (1 / 8) z (2 / 3)) volume 0 1 ∧
    IntervalIntegrable (fun z => mutationGreen 1 (1 / 8) (5 / 6) z *
      mutationGreen 1 (1 / 8) z (2 / 3)) volume 0 1 := by
  have h := (meanAgeIncludingFixation 1 (1 / 8) (by norm_num) (by norm_num) (by norm_num)).2
    (2 / 3) (by norm_num)
  exact ⟨h.1 (1 / 3) (by norm_num), h.1 (5 / 6) (by norm_num)⟩

/-- The interior age ratio has its specified nonzero-mutation limit. -/
theorem age_ratio :
    IntervalIntegrable (fun z : ℝ => (1 - (1 - z) ^ (1 / 2 : ℝ)) /
      (z * (1 - z) ^ (1 / 2 : ℝ))) volume 0 (2 / 3) ∧
    IntervalIntegrable (fun z : ℝ => 1 / (z * (1 - z) ^ (1 / 2 : ℝ))) volume (2 / 3) 1 ∧
    Tendsto (fun p => mutationAgeConvolution 1 (1 / 8) (2 / 3) p /
      mutationGreen 1 (1 / 8) p (2 / 3)) (𝓝[>] 0)
      (𝓝 (8 * ((∫ z in (0 : ℝ)..(2 / 3),
        (1 - (1 - z) ^ (1 / 2 : ℝ)) / (z * (1 - z) ^ (1 / 2 : ℝ))) +
        (1 - (1 - (2 / 3 : ℝ)) ^ (1 / 2 : ℝ)) *
          ∫ z in (2 / 3 : ℝ)..1, 1 / (z * (1 - z) ^ (1 / 2 : ℝ))))) := by
  have h := (meanAgeIncludingFixation 1 (1 / 8) (by norm_num) (by norm_num) (by norm_num)).2
    (2 / 3) (by norm_num)
  convert h.2 using 1 <;> norm_num

end DomainsTest.Biology.MeanAgeIncludingFixation
