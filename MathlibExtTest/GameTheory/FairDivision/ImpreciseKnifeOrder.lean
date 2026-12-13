/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.ImpreciseKnifeOrder
import Mathlib.Tactic

open MathlibExt.GameTheory.ImpreciseKnifeOrder

example : stage (1 / 8) (1 / 2) (3 / 8)=1 / 4 := by norm_num [stage]
