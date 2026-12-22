/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.LossyExchangeRing
import Mathlib.Tactic

open MathlibExt.GameTheory.LossyExchangeRing

example : survey (!·) (fun b : Bool => if b then 2 else 0) (1 / 2) false 2=1 := by norm_num [survey]
