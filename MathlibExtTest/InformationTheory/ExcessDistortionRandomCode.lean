/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ExcessDistortionRandomCode

open InformationTheory Real

-- The book and encoder are chosen before γ, even when the rate budget is only one message.
example (p : PMF Bool) (W : Bool → PMF Bool) (d : Bool → Bool → ℝ) (D : ℝ) :
    ∃ (f : Bool → Fin 1) (c : Fin 1 → Bool), ∀ γ : ℝ, 0 < γ →
      (∑ x, if D < d x (c (f x)) then (p x).toReal else 0) ≤ exp (-1/γ) +
        ∑ x, (p x).toReal * ∑ y, if D < d x y ∨ γ * ((p.bind W) y).toReal < (W x y).toReal
          then (W x y).toReal else 0 := by
  simpa only [Nat.cast_one] using exists_excess_distortion_code p W d D 1 (by decide)
