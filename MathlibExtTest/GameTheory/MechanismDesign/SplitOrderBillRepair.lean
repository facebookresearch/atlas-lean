/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SplitOrderBillRepair
import Mathlib.Tactic

open MathlibExt.GameTheory.SplitOrderBillRepair

example : bill (fun i => i + 2) [2, 3, 2]=13 := by decide
