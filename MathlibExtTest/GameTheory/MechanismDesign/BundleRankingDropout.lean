/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BundleRankingDropout
import Mathlib.Tactic

open MathlibExt.GameTheory.BundleRankingDropout

example : revenue (1 / 3) 0 2 2=4 / 3 := by norm_num [revenue]
