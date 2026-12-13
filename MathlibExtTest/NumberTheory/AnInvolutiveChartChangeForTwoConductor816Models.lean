/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AnInvolutiveChartChangeForTwoConductor816Models

import Mathlib

example (x z y : ℚ) :
    y ^ 2 + (2 * (-x) ^ 3 + (2 * x + z) * (3 * (-x) + (2 * x + z)) *
      (4 * (-x) + (2 * x + z))) * y + (-x) ^ 6 =
    y ^ 2 + (2 * x ^ 3 - 4 * x ^ 2 * z - x * z ^ 2 + z ^ 3) * y + x ^ 6 :=
  (MetaMathlibExt.an_involutive_chart_change_for_two_conductor816_models ℚ).1 x z y
