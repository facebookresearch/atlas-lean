/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.LileyMeanField

/-!
# Tests for the Liley mean field model of the EEG

Witnesses for the declarations of `Domains.Biology.Neuroscience.LileyMeanField` with the
parameters `per = 1`, `ν = 500`, `τ = F = σ = 1`, `μ = 0`, `V_EX = 1`, `V_IX = -1`,
`γ_EE = γ_EI = 500`, `γ_IE = γ_II = 100`, `Υ = 1`, `N = M = 1` and `Λ = 1/2`:

* the parameters are in their ranges, the firing rate is in `(0, 1)`, and the parameters are in the
  ranges of Table 1 of the source used for the absorbing sets;
* `θ = 0.01` satisfies the hypotheses `AbsorbingHyp` of the absorbing sets;
* the zero state has norm `0`.
-/

open Domains.Biology.Neuroscience.LileyMeanField

namespace DomainsTest.Biology.Neuroscience.LileyMeanField

/-- The parameters of the test. -/
noncomputable def params : Params where
  per := 1
  ν := 500
  τ _ := 1
  F _ := 1
  σ _ := 1
  μ _ := 0
  V Y _ := if Y = 0 then 1 else -1
  γ Y _ := if Y = 0 then 500 else 100
  Υ _ _ := 1
  N _ _ := 1
  M _ := 1
  Λ _ := 1 / 2

example : params.IsValid where
  per_pos := by norm_num [params]
  ν_pos := by norm_num [params]
  pop_pos _ := by norm_num [params]
  syn_pos Y _ := by fin_cases Y <;> norm_num [params]
  cort_pos _ := by norm_num [params]
  V_sign _ := by norm_num [params]

example (u : ℝ) : 0 < params.f 0 u ∧ params.f 0 u < 1 :=
  have hp : params.IsValid :=
    { per_pos := by norm_num [params]
      ν_pos := by norm_num [params]
      pop_pos _ := by norm_num [params]
      syn_pos Y _ := by fin_cases Y <;> norm_num [params]
      cort_pos _ := by norm_num [params]
      V_sign _ := by norm_num [params] }
  ⟨Params.f_pos hp 0 u, by simpa [params] using Params.f_lt hp 0 u⟩

example : params.InTable1Ranges := by
  norm_num [Params.InTable1Ranges, params]

example : params.AbsorbingHyp 0.01 :=
  Params.absorbingHyp_of_ranges (by norm_num [Params.InTable1Ranges, params]) (by norm_num)
    (by norm_num)

example : State.zero.enorm 1 = 0 :=
  State.enorm_zero 1

end DomainsTest.Biology.Neuroscience.LileyMeanField
