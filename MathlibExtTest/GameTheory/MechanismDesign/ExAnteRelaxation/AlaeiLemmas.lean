/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiLemmas
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

-- One unit of capacity fixes a unique interior threshold.
example : 1 < alaeiThreshold ∧ alaeiThreshold < 2 ∧ alaeiQ alaeiThreshold = 1 :=
  ⟨one_lt_alaeiThreshold, alaeiThreshold_lt_two, alaeiQ_alaeiThreshold⟩
example {p : ℝ} (hp : 1 < p) (h : alaeiQ p = 1) : p = alaeiThreshold := eq_alaeiThreshold hp h
example : 2 ≤ alaeiRho := two_le_alaeiRho
example : alaeiV 2 - alaeiQ 2 ≥ 0 := alaeiV_sub_alaeiQ_nonneg (by norm_num)
