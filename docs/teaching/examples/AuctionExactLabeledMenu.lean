/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue.ScalarBenchmarks
import Mathlib.Tactic.NormNum

/-! This client is deliberately independent of the module's utility_table RHS: it transcribes
both ordered allocation coordinates and each charged amount from the exercise itself. -/
open MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue

example : ((menuOutcome .lottery .left).alloc .first, (menuOutcome .lottery .left).alloc .second,
    (menuOutcome .lottery .left).payment) = (1 / 2, 0, 1 / 2) := by
  norm_num [menuOutcome, gets, charge, indicator, coinMean]

example : ((menuOutcome .lottery .right).alloc .first, (menuOutcome .lottery .right).alloc .second,
    (menuOutcome .lottery .right).payment) = (0, 1, 2) := by
  norm_num [menuOutcome, gets, charge, indicator, coinMean]

example : (utility .left (menuOutcome .lottery .outside), utility .left (menuOutcome .lottery .left),
    utility .left (menuOutcome .lottery .right), utility .left (menuOutcome .lottery .bundle)) =
      (0, 1 / 2, -2, -3) := by norm_num [utility, value, menuOutcome, gets, charge, indicator, coinMean]

example : (utility .right (menuOutcome .lottery .outside), utility .right (menuOutcome .lottery .left),
    utility .right (menuOutcome .lottery .right), utility .right (menuOutcome .lottery .bundle)) =
      (0, -1 / 2, 0, -3) := by norm_num [utility, value, menuOutcome, gets, charge, indicator, coinMean]

example : (utility .high (menuOutcome .lottery .outside), utility .high (menuOutcome .lottery .left),
    utility .high (menuOutcome .lottery .right), utility .high (menuOutcome .lottery .bundle)) =
      (0, 1, 1, 1) := by norm_num [utility, value, menuOutcome, gets, charge, indicator, coinMean]
