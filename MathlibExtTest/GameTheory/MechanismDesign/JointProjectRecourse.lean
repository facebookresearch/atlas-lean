/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JointProjectRecourse
import Mathlib.Tactic

open MathlibExt.GameTheory.JointProjectRecourse

example : retained 2 (1 / 2) (1 / 3) (1 / 3)=1 / 6 := by norm_num [retained]
