/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.MarkdownAvailability
import Mathlib.Tactic

open MathlibExt.GameTheory.MarkdownAvailability

example : receipts 8 4 12 (1 / 2) = 8 ∧ receipts 8 4 12 1 = 4 := by norm_num [receipts]
