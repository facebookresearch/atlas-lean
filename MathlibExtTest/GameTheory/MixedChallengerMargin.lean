/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MixedChallengerMargin
import Mathlib.Tactic

open MathlibExt.GameTheory.MixedChallengerMargin

example : let A : Fin 3 → Fin 3 → ℝ := fun i j =>
    if i=0 ∨ j=0 then 0 else if i=j then -1 else 2
    pay A 1 (1 / 2) 0 < (1 / 2) * pay A 1 (1 / 2) 1 + (1 / 2) * pay A 1 (1 / 2) 2 := by
  norm_num [pay]
