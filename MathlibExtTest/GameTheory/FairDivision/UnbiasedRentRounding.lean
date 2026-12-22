/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.UnbiasedRentRounding
import Mathlib.Tactic

open MathlibExt.GameTheory.UnbiasedRentRounding

example : envy (1 / 100) 0=1 / 50 ∧ envy (1 / 100) 1=99 / 50 := by norm_num [envy]
