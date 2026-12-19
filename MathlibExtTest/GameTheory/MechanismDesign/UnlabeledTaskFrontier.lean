/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.UnlabeledTaskFrontier
import Mathlib.Tactic

open MathlibExt.GameTheory.UnlabeledTaskFrontier

example : net 2 1 0 2 (1 / 4) (1 / 2)=0 := by norm_num [net]
