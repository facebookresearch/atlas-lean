/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ParallelMixingDeficit
import Mathlib.Tactic

open MathlibExt.GameTheory.ParallelMixingDeficit

example : parallel 3 3 - (parallel 1 5 + parallel 5 1) / 2 = 2 / 3 := by norm_num [parallel]
