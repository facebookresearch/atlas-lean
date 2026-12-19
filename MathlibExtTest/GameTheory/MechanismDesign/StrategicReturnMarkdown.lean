/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.StrategicReturnMarkdown
import Mathlib.Tactic

open MathlibExt.GameTheory.StrategicReturnMarkdown

example : receipts (1 / 2) 1 (3 / 4) (1 / 2) (1 / 2)=3 / 8 := by norm_num [receipts]
