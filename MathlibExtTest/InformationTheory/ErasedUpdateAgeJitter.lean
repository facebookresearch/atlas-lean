/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ErasedUpdateAgeJitter
import Mathlib.Tactic

open Finset InformationTheory

-- Equally likely gaps 1 and 3 have mean 2. With independent half-success retries,
-- the excess over the constant-gap age 3 is exactly one quarter.
example (A B : ℝ) (e₁ : A = 2 + (1 / 2) * A) (e₂ : B = 5 + (1 / 2) * (4*A + B)) :
    B / (2*A) - 3 = 1 / 4 := by
  let w := fun _ : Bool => (1 / 2 : ℝ)
  let x := fun i : Bool => if i then (3 : ℕ) else 1
  have h := erased_update_age_jitter w x 2 0 (1/2) (by intros; norm_num [w])
    (by norm_num [w]) (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by norm_num) (by norm_num [w,x])
  have e := h.2.2 A B (by norm_num; linarith only [e₁]) (by norm_num [w,x]; linarith only [e₂])
  norm_num [w,x] at e
  linarith only [e.1]
