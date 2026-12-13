/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FixedClearanceQuotes
import Mathlib.Tactic

open MathlibExt.GameTheory.FixedClearanceQuotes

example : receipts (1 / 2) (1 / 4)=19 / 64 := by norm_num [receipts]
