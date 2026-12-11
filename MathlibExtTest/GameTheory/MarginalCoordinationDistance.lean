/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MarginalCoordinationDistance
import Mathlib.Tactic

open MathlibExt.GameTheory.MarginalCoordinationDistance

example : Obedient (1 / 2) (1 / 2) (1 / 5) (4 / 5) (2 / 5) := by norm_num [Obedient]
example : ¬ Obedient (1 / 2) (1 / 2) (1 / 5) (4 / 5) (1 / 4) := by norm_num [Obedient]
