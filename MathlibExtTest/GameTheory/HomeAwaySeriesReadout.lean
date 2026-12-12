/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.HomeAwaySeriesReadout
import Mathlib.Tactic

open MathlibExt.GameTheory.HomeAwaySeriesReadout

example : series (3 / 4) (1 / 4)=21 / 32 := by norm_num [series]
