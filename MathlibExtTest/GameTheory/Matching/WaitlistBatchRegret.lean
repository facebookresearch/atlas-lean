/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.WaitlistBatchRegret
import Mathlib.Tactic

open MathlibExt.GameTheory.WaitlistBatchRegret

example : returns 4 2 (1 / 2) (1 / 2) (3 / 4) (1 / 4) = (7 / 2, 3) := by norm_num [returns]
