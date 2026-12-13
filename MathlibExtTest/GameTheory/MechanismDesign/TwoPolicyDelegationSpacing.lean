/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TwoPolicyDelegationSpacing
import Mathlib.Tactic

open MathlibExt.GameTheory.TwoPolicyDelegationSpacing

example : loss 0 (1 / 4) (3 / 4)=1 / 48 := by norm_num [loss]
