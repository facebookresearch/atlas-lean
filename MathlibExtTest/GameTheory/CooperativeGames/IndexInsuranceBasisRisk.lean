/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.IndexInsuranceBasisRisk
import Mathlib.Tactic

open MathlibExt.GameTheory.IndexInsuranceBasisRisk

example : bill (1 / 2) (1 / 2) (1 / 4) 0 2 0 = 3 / 4 := by norm_num [bill]
