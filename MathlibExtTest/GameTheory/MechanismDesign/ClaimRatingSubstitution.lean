/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ClaimRatingSubstitution
import Mathlib.Tactic

open MathlibExt.GameTheory.ClaimRatingSubstitution

example : bill 2 6 (1 / 2) (1 / 8) 3=11 / 8 := by norm_num [bill]
