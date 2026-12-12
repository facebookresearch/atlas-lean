/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AbstentionContinuation
import Mathlib.Tactic

open MathlibExt.GameTheory.AbstentionContinuation

example : risk 4 (1 / 2) (1 / 4) (1 / 2) (1 / 2) = 37 / 8 := by norm_num [risk]
example : risk 4 2 0 1 0 = 6 := by norm_num [risk]
