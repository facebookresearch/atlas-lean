/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.OpposedCutBuyout
import Mathlib.Tactic

open MathlibExt.GameTheory.OpposedCutBuyout

example : gains (1 / 6) (2 / 27)=gains (1 / 2) (2 / 27) := by norm_num [gains]
