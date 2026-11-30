/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.EigenvalueLiftModLambda

open MetaMathlibExt.DeligneSerre67

/-- A prime not dividing `N * ℓ` does not divide `N`. -/
example : ¬(7 : ℕ) ∣ 5 :=
  not_dvd_left_of_not_dvd_mul (N := 5) (ℓ := 3) (by norm_num)
