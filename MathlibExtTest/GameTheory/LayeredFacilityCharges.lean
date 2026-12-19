/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LayeredFacilityCharges
import Mathlib.Tactic

open MathlibExt.GameTheory.LayeredFacilityCharges MathlibExt.GameTheory.ShapleyValue

example : shapleyFormula (activation (Finset.univ : Finset Bool)) true = 1 / 2 := by
  rw [single_layer _ (by simp)]; norm_num
