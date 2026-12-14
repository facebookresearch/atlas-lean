/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.StandbyAdLayoutRevenue
import Mathlib.Tactic

open MathlibExt.GameTheory.StandbyAdLayoutRevenue

example : receipts (1 / 3) (1 / 6) (3 / 4)=3 / 8 := by norm_num [receipts]
