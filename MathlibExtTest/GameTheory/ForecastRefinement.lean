/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ForecastRefinement
import Mathlib.Tactic

open MathlibExt.GameTheory.ForecastRefinement

example : expected 1 1 - expected 1 (1 / 2) = 1 / 2 := by norm_num [expected]
example : expected (3 / 4) (3 / 4) - expected (3 / 4) (1 / 2) = 1 / 8 := by norm_num [expected]
example : expected (1 / 2) 0 = expected (1 / 2) 1 := by norm_num [expected]
