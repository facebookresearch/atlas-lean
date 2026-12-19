/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.OptionalSecondFiling
import Mathlib.Tactic

open MathlibExt.GameTheory.OptionalSecondFiling

example : gap 1=1 / 12 := by rw [gap, integral_pow]; norm_num
