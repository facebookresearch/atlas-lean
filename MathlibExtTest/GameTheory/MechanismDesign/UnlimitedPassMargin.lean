/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.UnlimitedPassMargin
import Mathlib.Tactic

open MathlibExt.GameTheory.UnlimitedPassMargin

example : margin 6 2 0 5 = 1 := by norm_num [margin]
