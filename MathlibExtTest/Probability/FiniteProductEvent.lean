/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiniteProductEvent
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin

/-! # Boundary cases for repeated finite events -/

-- There is one empty word even when the event contains no outcome.
example (w : Bool → ℕ) :
    (∑ x : Fin 0 → Bool, if ∀ i, x i ≠ x i then ∏ i, w (x i) else 0) = 1 := by
  simpa using Fintype.sum_prod_ite_forall w (fun a => a ≠ a) 0

-- Requiring both draws to be true squares the weight at true, not the total weight.
example (w : Bool → ℕ) :
    (∑ x : Fin 2 → Bool, if ∀ i, x i = true then ∏ i, w (x i) else 0) = w true ^ 2 := by
  simpa [Fintype.sum_bool] using Fintype.sum_prod_ite_forall w (· = true) 2
