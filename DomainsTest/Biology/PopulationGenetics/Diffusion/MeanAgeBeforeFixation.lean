/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.Diffusion.MeanAgeBeforeFixation
import Mathlib.Tactic.NormNum

/-!
# Concrete tests of mean age before fixation

`DomainsTest.Biology.MeanAgeBeforeFixation.zero_mutation` specializes the limit to
population size two, mutation rate zero and frequency one third.
`DomainsTest.Biology.MeanAgeBeforeFixation.positive_mutation` specializes it to
population size two, mutation rate one sixteenth and frequency two thirds.

Both frequencies are interior. The positive mutation example has `4 * N_e * v = 1/2`.
-/

namespace DomainsTest.Biology.MeanAgeBeforeFixation

open Filter Set
open scoped Topology

private theorem zero_mutation :
    let Φ := MathlibExt.Biology.PopulationGenetics.Diffusion.greenFunction
      (fun _ : ℝ => 0) (fun p : ℝ => p * (1 - p) / 4)
    let F := fun p : ℝ => ∫ z in (0 : ℝ)..1, Φ p z * Φ z (1 / 3)
    Tendsto (fun p : ℝ => F p / Φ p (1 / 3)) (𝓝[>] 0)
      (𝓝 (8 * ((∫ ξ in (0 : ℝ)..(1 / 3), (1 - (1 - ξ)) / ξ) +
        (1 / 2) * ∫ ξ in (1 / 3 : ℝ)..1, (1 - ξ) / ξ))) := by
  convert
    Domains.Biology.MeanAgeBeforeFixation.tendsto_meanAgeBeforeFixation_zero
      2 0 (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by constructor <;> norm_num) using 1
  norm_num

private theorem positive_mutation :
    let Φ := MathlibExt.Biology.PopulationGenetics.Diffusion.greenFunction
      (fun p : ℝ => -(1 / 16) * p) (fun p : ℝ => p * (1 - p) / 4)
    let F := fun p : ℝ => ∫ z in (0 : ℝ)..1, Φ p z * Φ z (2 / 3)
    Tendsto (fun p : ℝ => F p / Φ p (2 / 3)) (𝓝[>] 0)
      (𝓝 (16 * ((∫ ξ in (0 : ℝ)..(2 / 3), (1 - (1 - ξ) ^ (1 / 2 : ℝ)) / ξ) +
        (1 - (1 / 3 : ℝ) ^ (1 / 2 : ℝ)) / (1 / 3 : ℝ) ^ (1 / 2 : ℝ) *
          ∫ ξ in (2 / 3 : ℝ)..1, (1 - ξ) ^ (1 / 2 : ℝ) / ξ))) := by
  convert
    Domains.Biology.MeanAgeBeforeFixation.tendsto_meanAgeBeforeFixation_zero
      2 (1 / 16) (2 / 3) (by norm_num) (by norm_num) (by norm_num)
      (by constructor <;> norm_num) using 1
  norm_num

end DomainsTest.Biology.MeanAgeBeforeFixation
