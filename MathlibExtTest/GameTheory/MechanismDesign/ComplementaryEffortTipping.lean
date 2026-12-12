/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ComplementaryEffortTipping
import Mathlib.Tactic

open MathlibExt.GameTheory.ComplementaryEffortTipping

example : utility 4 2 1 1 = 3 := by norm_num [utility]
