/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExtremeTieBalanceStability
import Mathlib.Tactic

open InformationTheory Set

-- Fix a three-draw imbalance of one half. The tempting multiplier seven is too small.
example : let m := fun x : ℝ => 3*x/(1+x); let f := fun x : ℝ => 1/(5/4+2*x^2)
    ¬∀ x∈Ioo (0:ℝ) (1/4),∀ y∈Ioo (0:ℝ) (1/4),(m y-m x)^2≤7*|f y-f x| := by
  intro m f all
  have h := (extreme_tie_balance_stability (1/2) (by constructor <;> norm_num)).1
  have cap : 9*(1+(1/2:ℝ)^2)^2/(4*(1/2))≤7 := by
    apply h.2; intro x xi y yi
    norm_num at xi yi ⊢; simpa only [m,f,one_div] using all x xi y yi
  norm_num at cap
