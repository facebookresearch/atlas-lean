/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoCertifiedPeriodIntervalsForTheFirstCurveOfConductorTwentyFour

import Mathlib

example (x : ℝ) : x ^ 3 - x ^ 2 - 4 * x + 4 = (x + 2) * (x - 1) * (x - 2) :=
  MetaMathlibExt.two_certified_period_intervals_for_the_first_curve_of_conductor_twenty_four.1 x
