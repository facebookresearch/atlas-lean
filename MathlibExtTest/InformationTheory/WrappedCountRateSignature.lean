/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.WrappedCountRateSignature
import Mathlib.Tactic

open Complex InformationTheory

-- A parity readout with a Poisson mean log 2 has signature 1/4. No other
-- nonnegative mean produces the same signature, despite losing the count itself.
example : let S := fun r : ℝ => ∑' j : ℕ,(Real.exp (-r):ℂ)*(r:ℂ)^j/(j.factorial:ℂ)*(-1:ℂ)^(j%2)
    ∀ r : ℝ, S r=S (Real.log 2) ↔ r=Real.log 2 := by
  intro S r
  exact (wrapped_count_rate_signature 2 (-1) (by norm_num) (by norm_num)).2.1 r (Real.log 2)
