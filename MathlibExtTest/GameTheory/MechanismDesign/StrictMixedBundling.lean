/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.StrictMixedBundling
import Mathlib.Tactic

open MathlibExt.GameTheory.StrictMixedBundling

example : wants 3 3 (7 / 2) (7 / 2) (11 / 2) 3 := by intro j ne; fin_cases j <;> norm_num at *
