/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AlternatingOfferMemory
import Mathlib.Tactic

open MathlibExt.GameTheory.AlternatingOfferMemory

example : share [1 / 2, 1 / 4] 1 = 5 / 8 := by norm_num [share]
example : share [1 / 2, 0, 1] 0 = share [1 / 2, 0, 1] 1 := by norm_num [share]
