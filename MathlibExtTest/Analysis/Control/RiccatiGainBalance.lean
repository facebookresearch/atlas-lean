/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.RiccatiGainBalance
import Mathlib.Algebra.Order.Star.Real

open Matrix ControlTheory.QuadraticStorage

-- With A = Q = C = 0 and P = B = I, the residual vanishes. The bound then
-- holds even at level one, for arbitrary states and disturbances of the same dimension.
example {n : Type*} [Fintype n] [DecidableEq n] (x v : n → ℝ) :
    x ⬝ᵥ x + feedbackStorageRate (0 : Matrix n n ℝ) 1 1 0 x v ≤ v ⬝ᵥ v := by
  have h := riccati_supply_le (0 : Matrix n n ℝ) 1 0 0 1 (e := 1) zero_lt_one
    (by simp) (by simpa using (PosSemidef.zero : (0 : Matrix n n ℝ).PosSemidef)) x v
  simpa using h
