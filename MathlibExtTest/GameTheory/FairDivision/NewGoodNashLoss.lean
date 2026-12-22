/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.NewGoodNashLoss
import Mathlib.Tactic

open MathlibExt.GameTheory.NewGoodNashLoss

example : gains 6 false 5=(12, 9) ∧ gains 6 true 12=(10, 18) := by norm_num [gains, Nat.testBit]
