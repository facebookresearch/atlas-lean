/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TrainingRepaymentMobility
import Mathlib.Tactic

open MathlibExt.GameTheory.TrainingRepaymentMobility

example : avg 8 3 1=4 := by norm_num [avg]
