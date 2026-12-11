/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshTranslationPeriodDistance
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (z : BoolCube n)
    (h : ∀ S : Finset (Fin n), cubeChi n S z ≠ -1 → boolFourierCoeff n f S = 0) :
    ∀ x, f (cubeMul x z) = - f x := by
  have H := (walsh_translation_period_distance f z (-1) (Or.inr rfl)).2.2.2.mpr
    (fun S hS => h S (mem_filter.mp hS).2)
  simpa only [neg_one_mul] using H
