/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.MenstrualCycleInhibinDelay

/-!
# Tests of the menstrual cycle model with inhibin delay

Progesterone has no constant term, and a solution satisfies the last luteal equation (S13).
-/

namespace DomainsTest.Biology.Physiology.MenstrualCycleInhibinDelay

open WantedExt.Biology.MenstrualCycleInhibinDelayWanted

example (p : Parameters) (x : State) :
    progesterone p x = p.p₁ * x.Lut₃ + p.p₂ * x.Lut₄ := by
  simp [progesterone, p.p0_eq]

example (p : Parameters) (x : ℝ → State)
    (h : (menstrualCycleInhibinDelayModel p).1 x) (t : ℝ) :
    HasDerivAt (fun s => (x s).Lut₄) (p.k₃ * (x t).Lut₃ - p.k₄ * (x t).Lut₄) t :=
  (((menstrualCycleInhibinDelayModel p).2 x).mp h t).2.2.2.2.2.2.2.2.2.2.2.2

end DomainsTest.Biology.Physiology.MenstrualCycleInhibinDelay
