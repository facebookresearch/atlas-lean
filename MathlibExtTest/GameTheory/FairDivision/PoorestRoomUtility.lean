/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.PoorestRoomUtility
import Mathlib.Tactic

open MathlibExt.GameTheory.PoorestRoomUtility

example : Fair 8 4 2 6 8 5 := by norm_num [Fair]
example : ¬ Fair 8 4 2 6 8 7 := by norm_num [Fair]
