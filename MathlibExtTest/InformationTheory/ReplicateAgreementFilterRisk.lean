/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReplicateAgreementFilterRisk
import Mathlib.Tactic

open Set Real MeasureTheory InformationTheory

-- Keeping the closest three quarters means a half-gap at most one half.
-- Their integrated squared midpoint error, before dividing by mass, is 5/32.
example : (∫ d in (0:ℝ)..1/2,∫ m in -(1-d)..1-d,m^2)=5/32 := by
  have h := (replicate_agreement_filter_risk (3/4) (by constructor <;> norm_num)).2.2.1
  norm_num [Real.sqrt_div] at h ⊢
  linarith only [h]
