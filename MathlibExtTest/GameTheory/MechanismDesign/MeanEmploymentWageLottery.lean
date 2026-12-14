/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.MeanEmploymentWageLottery
import Mathlib.Tactic

open MathlibExt.GameTheory.MeanEmploymentWageLottery

example : wages 1=2 ∧ wages 2=2 := by norm_num [wages]
