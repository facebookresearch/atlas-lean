/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LockedTicketPool
import Mathlib.Tactic

open MathlibExt.GameTheory.LockedTicketPool

example : fraction 8 2 4 = 1 / 2 := by norm_num [fraction]
