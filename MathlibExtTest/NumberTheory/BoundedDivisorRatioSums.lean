/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedDivisorRatioSums

open MathlibExt.NumberTheory.DivisorRatioPowerSumErdosProblem1099Wanted

example : ∃ C : ℝ, ∃ᶠ n in Filter.atTop, divisorRatioPowerSum (3 / 2) n ≤ C :=
  divisorRatioPowerSumLiminfFinite_holds (3 / 2) (by norm_num)
