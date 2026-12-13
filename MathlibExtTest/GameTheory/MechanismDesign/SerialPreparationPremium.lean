/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SerialPreparationPremium
import Mathlib.Tactic

open MathlibExt.GameTheory.SerialPreparationPremium

example : stage 2 (stage 1 1)=1 / 16 := by norm_num [stage]
