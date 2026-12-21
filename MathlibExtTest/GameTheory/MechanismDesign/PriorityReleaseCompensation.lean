/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PriorityReleaseCompensation
import Mathlib.Tactic

open MathlibExt.GameTheory.PriorityReleaseCompensation

example : proceeds (3 / 4) (1 / 4) (1 / 4)=(5 / 16, 1 / 16) := by norm_num [proceeds]
