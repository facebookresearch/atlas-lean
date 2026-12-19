/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DuplicateReceiptMix
import Mathlib.Tactic

open MathlibExt.GameTheory.DuplicateReceiptMix

example : fee 1 (2 / 9) (11 / 18) - fee 1 (2 / 9) (2 / 3)=1 / 324 := by norm_num [fee]
