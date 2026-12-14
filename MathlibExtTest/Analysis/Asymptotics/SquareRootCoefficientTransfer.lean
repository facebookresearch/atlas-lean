/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */

module

public import MathlibExt.Analysis.Asymptotics.SquareRootCoefficientTransfer

@[expose] public section

namespace MathlibExtTest.Analysis.Asymptotics.SquareRootCoefficientTransfer

open MathlibExt.Analysis.Asymptotics.SquareRootCoefficientTransfer

example : sqrtOneSubSeries 2 ^ 2 =
    1 - PowerSeries.C (2 : ℝ)⁻¹ * PowerSeries.X :=
  sqrtOneSubSeries_sq 2

example : PowerSeries.coeff 1 (sqrtOneSubSeries 2) = -(1 / 4 : ℝ) := by
  rw [show 1 = 0 + 1 by omega, coeff_sqrtOneSubSeries_succ]
  norm_num [Nat.centralBinom]

end MathlibExtTest.Analysis.Asymptotics.SquareRootCoefficientTransfer
