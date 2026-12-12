/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingEightTwentyFourAIMGeometryProblem280Wanted

open MathlibExt.Geometry.SpherePackingEightTwentyFourAIMGeometryProblem280Wanted
open MathlibExt.Geometry.KeplerPackingComparison (Δ)

-- Each half of the statement, in the form `Δ d = …`.
example : Δ 8 = Real.pi ^ 4 / 384 :=
  spherePackingDensityEightTwentyFour_holds.1

example : Δ 24 = Real.pi ^ 12 / (Nat.factorial 12 : ℝ) :=
  spherePackingDensityEightTwentyFour_holds.2
