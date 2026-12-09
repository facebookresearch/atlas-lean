/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.MenstrualCycleOvarianHormoneDelays

/-!
# Tests for the menstrual cycle model with ovarian-hormone delays

The ovarian hormones reduce to their baselines without ovarian tissue, release vanishes with an
empty releasable pool, and the model gives each of its equations, the last luteal stage included.
-/

namespace Domains.Biology.Physiology.MenstrualCycleOvarianHormoneDelays

/-- Without secondary or primary follicles or a fourth luteal stage, estradiol is its baseline. -/
example (p : Parameters) (x : State) (h₁ : x.SeF = 0) (h₂ : x.PrF = 0) (h₃ : x.Lut₄ = 0) :
    estradiol p x = p.e₀ := by
  simp [estradiol, h₁, h₂, h₃]

/-- Without the third and fourth luteal stages, progesterone is its baseline. -/
example (p : Parameters) (x : State) (h₁ : x.Lut₃ = 0) (h₂ : x.Lut₄ = 0) :
    progesterone p x = p.p₀ := by
  simp [progesterone, h₁, h₂]

/-- An empty releasable LH pool releases no LH. -/
example (p : Parameters) (x : State) (h : x.RP_LH = 0) : lhRelease p x = 0 := by
  simp [lhRelease, h]

/-- An empty releasable FSH pool releases no FSH. -/
example (p : Parameters) (x : State) (h : x.RP_FSH = 0) : fshRelease p x = 0 := by
  simp [fshRelease, h]

/-- A trajectory satisfying the model at `t` has the second equation, for blood LH, at `t`. -/
example (p : Parameters) (x : ℝ → State) (t : ℝ) (h : MenstrualCycleModel p x t) :
    HasDerivAt (fun s => (x s).LH) (lhRelease p (x t) / p.v - p.a_LH * (x t).LH) t :=
  h.2.1

/-- A trajectory satisfying the model at `t` has the last equation, for the fourth luteal stage. -/
example (p : Parameters) (x : ℝ → State) (t : ℝ) (h : MenstrualCycleModel p x t) :
    HasDerivAt (fun s => (x s).Lut₄) (p.k₃ * (x t).Lut₃ - p.k₄ * (x t).Lut₄) t :=
  h.2.2.2.2.2.2.2.2.2.2.2.2

end Domains.Biology.Physiology.MenstrualCycleOvarianHormoneDelays
