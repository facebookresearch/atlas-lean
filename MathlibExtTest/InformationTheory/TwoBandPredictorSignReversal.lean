/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoBandPredictorSignReversal
import Mathlib.Tactic

open InformationTheory Set

-- A forecast that ignores the latest observation cannot match the optimum
-- across the bands [-1,-1/4] and [1/2,1], even with a free older-lag weight.
example : let U := Icc (-1:ℝ) (-(1/4)) ∪ Icc (1/2:ℝ) 1
    let R := fun a b t : ℝ => 1+a^2+b^2+2*a*b*t-2*a*t-2*b*t^2
    ∃ a b : ℝ,∀ y : ℝ,∃ t∈U,R a b (1/2)<R 0 y t := by
  intro U R
  obtain ⟨a,b,neg,_,_,_,all⟩ := two_band_predictor_sign_reversal (1/4) (1/2) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨a,b,?_⟩; intro y; by_contra! bound
  have e := ((all 0 y).mp bound).1; linarith only [neg,e]
