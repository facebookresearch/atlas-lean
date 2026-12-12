/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.SterileInsectIntegrodifference

/-! Tests for the sterile-insect integrodifference model: values of the Ricker growth and the
mating fraction, the substitution that turns the stationarity condition into the cubic, and
the monotonicity that makes its root unique. -/

open Set

namespace DomainsTest.Biology.Ecology.SterileInsectIntegrodifference

open Domains.Biology.Ecology.SterileInsectIntegrodifference

/-- Without density feedback the Ricker growth is `A W`. -/
theorem ricker_zero_feedback (A W : ℝ) (y : Unit) :
    ricker A (fun _ => 0) W y = A * W := by
  simp [ricker]

/-- Releasing as many sterile insects as there are wild ones halves the fertile matings:
`W / (W + 1 · W) = 1/2` for `W = 2`. -/
theorem matingFraction_one : matingFraction 1 2 2 = 1 / 2 := by
  norm_num [matingFraction]

/-- No release leaves every mating fertile. -/
theorem matingFraction_zero {W Wbar : ℝ} (hW : W ≠ 0) : matingFraction 0 W Wbar = 1 := by
  simp [matingFraction, hW]

/-- The fertile-mating probability is a probability at concrete values. -/
theorem matingFraction_mem_Icc_value : matingFraction 3 2 5 ∈ Icc (0 : ℝ) 1 :=
  matingFraction_mem_Icc (by norm_num) (by norm_num) (by norm_num)

/-- The stationarity condition at `A₁ = 0` is `C + D r`, which vanishes at `r = -C/D`; at
`C = 1`, `D = 2` that is `-1/2`. -/
theorem stationarity_zero_coefficient : stationarity 0 1 1 2 (-(1 / 2)) = 0 := by
  norm_num [stationarity]

/-- The substitution `X = 1 + B r` turns the stationarity condition into the cubic: at
`A₁ = 1`, `B = 1`, `C = 1`, `D = 2` and `r = 1`, both sides are tested through the
equivalence. -/
theorem stationarity_iff_cubic_value :
    stationarity 1 1 1 2 1 = 0 ↔
      (1 + 1 * (1 : ℝ)) ^ 3 + cubicCoeffB 1 1 2 * (1 + 1 * (1 : ℝ)) ^ 2 +
        cubicCoeffD 1 1 2 = 0 :=
  stationarity_eq_zero_iff_cubic (by norm_num) (by norm_num) (by norm_num)

/-- With a nonnegative `A₁` the stationarity condition is strictly increasing, so it has at
most one zero: here `stationarity 1 1 1 2` is increasing on `[0, ∞)`. -/
theorem strictMonoOn_value : StrictMonoOn (stationarity 1 1 1 2) (Ici 0) :=
  strictMonoOn_stationarity (by norm_num) (by norm_num) (by norm_num)

/-- A strictly increasing function has at most one zero on `[0, ∞)`: the uniqueness the
source's argument gives. -/
theorem unique_zero_of_strictMono {u v : ℝ} (hu : u ∈ Ici (0 : ℝ)) (hv : v ∈ Ici (0 : ℝ))
    (h1 : stationarity 1 1 1 2 u = 0) (h2 : stationarity 1 1 1 2 v = 0) : u = v :=
  strictMonoOn_value.injOn hu hv (h1.trans h2.symm)

end DomainsTest.Biology.Ecology.SterileInsectIntegrodifference
