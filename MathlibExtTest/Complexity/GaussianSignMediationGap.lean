/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianSignMediationGap
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real Set

example (a A B D : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) (mass : A + B + B + D = 1)
    (marg : A + B - B - D = 2 * arcsin a / π) (pair : A + D - B - B = 2 * arcsin (a*a) / π) :
    A * D ≠ B ^ 2 := by
  have gap := ((gaussian_sign_mediation_gap a a ha ha).2 A B B D mass marg marg pair).2
  exact ne_of_gt (by nlinarith only [gap])
