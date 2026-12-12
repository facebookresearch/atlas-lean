/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MissingLabelRegret
import Mathlib.Tactic

open MathlibExt.GameTheory.MissingLabelRegret

example : regret (fun i : Bool => if i then 3 / 4 else 1 / 4) 0 0 0 {true} = -1 / 2 := by
  norm_num [regret, Finset.card_compl]
