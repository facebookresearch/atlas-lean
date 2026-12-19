/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.PowerSubstitutionEndpoint

open Set Real Filter BoxIntegral PowerSubstitutionEndpoint
open scoped Topology ContDiff

local notation "B" => (Box.mk (ι := Fin 1) 0 1 (fun _ => zero_lt_one))
local notation "U" => Ioo (0 : ℝ) 1

-- The square-root chart satisfies the open-set hypotheses, including a smooth inverse.
example : BijOn (fun x : ℝ => x ^ (1 / 2 : ℝ)) U U ∧
    ContDiffOn ℝ ∞ (fun y : ℝ => y ^ (2 : ℝ)) U ∧
    ∀ x ∈ U, 0 < deriv (fun t : ℝ => t ^ (1 / 2 : ℝ)) x := by
  obtain ⟨hB, -, -, -, hC, hD⟩ := power_chart (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨hB, by convert hC using 1; norm_num, fun x hx => (hD x hx).1⟩

-- Constant target and constant unweighted pullback; no endpoint assignment repairs the Jacobian.
example (w : ℝ → ℝ) (hw : ∀ x ∈ U, w x = |deriv (fun t : ℝ => t ^ (1 / 2 : ℝ)) x|) :
    BoxIntegral.Integrable B IntegrationParams.Riemann (fun _ => (1 : ℝ)) BoxAdditiveMap.volume ∧
    ¬ BoxIntegral.Integrable B IntegrationParams.Riemann (fun z => w (z 0))
      BoxAdditiveMap.volume := by
  refine ⟨(hasIntegral_const (1 : ℝ)).integrable, fun h => ?_⟩
  have hcrit := (tagged_weight_iff (a := 1 / 2) (b := 0) (by norm_num)
    (fun x hx => by simpa using hw x hx)).mp h
  norm_num at hcrit

-- At the threshold a=1/2, b=1, arbitrary finite endpoint values are harmless.
example (w : ℝ → ℝ) (hw : ∀ x ∈ U,
    w x = |deriv (fun t : ℝ => t ^ (1 / 2 : ℝ)) x| * x ^ (1 / 2 : ℝ)) :
    BoxIntegral.Integrable B IntegrationParams.Riemann (fun z => w (z 0)) BoxAdditiveMap.volume :=
  (tagged_weight_iff (a := 1 / 2) (b := 1) (by norm_num) (fun x hx => by simpa using hw x hx)
    ).mpr (by norm_num)

-- In the non-Riemann-integrable case the actual cutoff integrals still tend to one.
example : Tendsto (fun δ : ℝ => ∫ x in δ..1, |deriv (fun t : ℝ => t ^ (1 / 2 : ℝ)) x|)
    (𝓝[>] 0) (𝓝 1) := by
  simpa using (cutoff_values (a := 1 / 2) (b := 0) (by norm_num) (by norm_num)).2.1
