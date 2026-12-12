/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PublicMonitorFrontier
import Mathlib.Tactic

open MathlibExt.GameTheory.PublicMonitorFrontier

example : Consistent 3 1 (1 / 2) 0 0 3 1 := by norm_num [Consistent]
