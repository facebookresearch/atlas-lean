/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.GompertzKorfGrowth

open Biology.GompertzKorf Real Set
open MathlibExt.Probability.InhomogeneousLinearBirthDeath

-- At the threshold the curve is concave, with horizontal curvature only at the endpoint.
example : ConcaveOn ℝ (Ici 0) (growth 2 1 3) := concaveOn_growth (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)

-- Above the threshold, a positive inflection time: for a=4 and b=1 it occurs at t=1.
example : inflectionTime 4 1 = 1 := by norm_num [inflectionTime]

-- A continuous pure-birth law needs precisely the specified pointwise birth rate.
example {birth : ℝ → ℝ} (hc : ContinuousOn birth (Ici 0)) (hp : ∀ t, 0 ≤ t → 0 ≤ birth t) :
    (∀ t, 0 ≤ t → ∑' n : ℕ, n * transitionProb birth (fun _ ↦ 0) 0 t 2 n = growth 4 1 2 t) ↔
      EqOn birth (rate 4 1) (Ici 0) := by
  simpa using mean_eq_growth_iff_of_continuousOn (a := 4) (b := 1) (y := 2)
    (by norm_num) (by norm_num) hc (death := fun _ ↦ 0) continuousOn_const hp
