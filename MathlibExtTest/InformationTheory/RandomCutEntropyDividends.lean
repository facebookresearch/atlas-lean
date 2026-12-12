/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RandomCutEntropyDividends
import Mathlib.Tactic

open Real Finset MeasureTheory InformationTheory

-- Starting with one full cell, the first cut gains one half nat; the second
-- independently drawn cut contributes only one third on average.
example : let h := fun u : ℝ => negMulLog u+negMulLog (1-u)
    (∫ u in (0:ℝ)..1,h u)=1/2 ∧
      (∫ u in (0:ℝ)..1,(u^2+(1-u)^2)/2)=1/3 := by
  intro h
  have z := random_cut_entropy_dividends (I:=Unit) (fun _ => (1:ℝ)) (by simp) (by simp)
  constructor
  · simpa [h] using z.1 1
  · have eq := z.2.2.1; rw [z.2.1] at eq; norm_num at eq
    rw [intervalIntegral.integral_div]; exact eq
