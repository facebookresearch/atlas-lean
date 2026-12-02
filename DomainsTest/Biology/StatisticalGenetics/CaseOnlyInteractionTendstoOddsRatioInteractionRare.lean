/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.CaseOnlyInteractionTendstoOddsRatioInteractionRare
import Mathlib.Tactic.NormNum

/-!
# Tests for the rare-disease limit of the odds-ratio interaction

On `π_G = 1 / 2`, `π_E = 1 / 4` with relative risks `ρ_{10} = 2`, `ρ_{01} = 3`, `ρ_{11} = 5`,
the odds-ratio interaction tends to `5 / 6`. On `π_G = 1 / 3`, `π_E = 1 / 5` with relative
risks `ρ_{10} = 2`, `ρ_{01} = 4`, `ρ_{11} = 8`, it tends to `1`: there is no interaction.
-/

@[expose] public section

open Filter Topology WantedExt.Biology.StatisticalGenetics.CaseOnlyInteractionWanted
open Domains.Biology.StatisticalGenetics.CaseOnlyInteractionTendstoOddsRatioInteractionRare

namespace DomainsTest.Biology.StatisticalGenetics.CaseOnlyInteractionTendstoOddsRatioInteractionRare

-- With interaction (`ρ_{11} = 5 ≠ 2 * 3`), the rare-disease limit is `5 / 6`.
example : Tendsto (fun ε : ℝ => oddsRatioInteraction
      (ε * ((1 - 1 / 2) * (1 - 1 / 4))) ((1 - ε) * ((1 - 1 / 2) * (1 - 1 / 4)))
      (ε * 2 * (1 / 2 * (1 - 1 / 4))) ((1 - ε * 2) * (1 / 2 * (1 - 1 / 4)))
      (ε * 3 * ((1 - 1 / 2) * (1 / 4))) ((1 - ε * 3) * ((1 - 1 / 2) * (1 / 4)))
      (ε * 5 * (1 / 2 * (1 / 4))) ((1 - ε * 5) * (1 / 2 * (1 / 4))))
    (𝓝[>] 0) (𝓝 (5 / 6 : ℝ)) := by
  have h := tendsto_oddsRatioInteraction_rare (πG := 1 / 2) (πE := 1 / 4)
    (ρ10 := 2) (ρ01 := 3) (ρ11 := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (5:ℝ) / (2 * 3) = 5 / 6 by norm_num] at h
  exact h

-- Without interaction (`ρ_{11} = 8 = 2 * 4`), the rare-disease limit is `1`.
example : Tendsto (fun ε : ℝ => oddsRatioInteraction
      (ε * ((1 - 1 / 3) * (1 - 1 / 5))) ((1 - ε) * ((1 - 1 / 3) * (1 - 1 / 5)))
      (ε * 2 * (1 / 3 * (1 - 1 / 5))) ((1 - ε * 2) * (1 / 3 * (1 - 1 / 5)))
      (ε * 4 * ((1 - 1 / 3) * (1 / 5))) ((1 - ε * 4) * ((1 - 1 / 3) * (1 / 5)))
      (ε * 8 * (1 / 3 * (1 / 5))) ((1 - ε * 8) * (1 / 3 * (1 / 5))))
    (𝓝[>] 0) (𝓝 (1:ℝ)) := by
  have h := tendsto_oddsRatioInteraction_rare (πG := 1 / 3) (πE := 1 / 5)
    (ρ10 := 2) (ρ01 := 4) (ρ11 := 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (8:ℝ) / (2 * 4) = 1 by norm_num] at h
  exact h

end DomainsTest.Biology.StatisticalGenetics.CaseOnlyInteractionTendstoOddsRatioInteractionRare
