/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FlatBrierHoldoutPenalty
import Mathlib.Tactic

open InformationTheory Set

-- At one sample a flat curve can hide 4/27 fresh loss, with an endpoint prior center.
example : let V:=fun p : ℝ=>p*(1-p)
    let L:=fun p k m h t : ℝ=>V p+(t*V p+k^2*(m-p)^2)/(t+k)^2-2*h*V p/(t+k)
    ∃ p∈Ioo (0:ℝ) 1,∃ k>0,∃ m∈({0,1}:Set ℝ),
      (L p k m (1/2) 1=L p k m (1/2) 2 ∧ L p k m (1/2) 2=L p k m (1/2) 3) ∧
      (4/27:ℝ)=L p k m 0 1-L p k m (1/2) 1 := by
  intro V L; have h:=(flat_brier_holdout_penalty 1 (by decide)).2.1.1
  convert h using 2; norm_num [V,L]
