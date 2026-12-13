/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.RefundInspectionPeaks
import Mathlib.Tactic

open MathlibExt.GameTheory.RefundInspectionPeaks

example : utilities 2 0 1=(-2, 3 / 2) := by norm_num [utilities]
