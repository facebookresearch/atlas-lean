/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SegmentedPriceWelfare
import Mathlib.Tactic

open MathlibExt.GameTheory.SegmentedPriceWelfare

example : market 4 5=(0, 0) ∧ market 4 2=(4, 6) := by norm_num [market]
