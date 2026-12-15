/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.PiecewiseDeterministicWaningBoosting

/-!
# Waning and boosting: boundary-time tests
-/

namespace DomainsTest.Biology.Epidemiology.PiecewiseDeterministicWaningBoosting

open WantedExt.Biology.PiecewiseDeterministicWaningBoostingWanted
open ProbabilityTheory
open scoped NNReal

private def one : ImmuneLevel := ⟨1, by norm_num⟩

private def double : ImmuneLevel → ImmuneLevel := fun y =>
  ⟨2 * (y : ℝ), mul_pos (by norm_num) y.property⟩

private def waits : ExposureNoise := fun _ => 1

-- At age zero no exposure has occurred when the first wait is positive.
example : immunePath (Flow.id ℝ ImmuneLevel) double 0 one waits = one := by
  have h : PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) 0 waits = 0 := by
    apply PoissonProcess.count_of_gap _ _ _ (fun _ => by norm_num [waits])
    norm_num [PoissonProcess.arrivalTime, waits]
  simp [immunePath, h, postExposure]

-- The first arrival is included at the endpoint, so the state is already boosted.
example : immunePath (Flow.id ℝ ImmuneLevel) double 1 one waits = double one := by
  have h : PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) 1 waits = 1 := by
    apply PoissonProcess.count_of_gap _ _ _ (fun _ => by norm_num [waits])
    norm_num [PoissonProcess.arrivalTime, waits]
  simp [immunePath, h, postExposure]

end DomainsTest.Biology.Epidemiology.PiecewiseDeterministicWaningBoosting
