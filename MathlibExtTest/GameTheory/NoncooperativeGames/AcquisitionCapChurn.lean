/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.AcquisitionCapChurn
import Mathlib.Tactic

open MathlibExt.GameTheory.AcquisitionCapChurn

example : net 8 2 1=4 ∧ net 5 1 2=1 := by norm_num [net]
