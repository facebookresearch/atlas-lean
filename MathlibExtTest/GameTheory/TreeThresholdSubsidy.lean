/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TreeThresholdSubsidy
import Mathlib.Tactic

open MathlibExt.GameTheory.TreeThresholdSubsidy

example : bill 5 (.lower (.upper (.leaf 1 3) (.leaf 3 2)) (.leaf 6 10))=4 := by norm_num [bill]
