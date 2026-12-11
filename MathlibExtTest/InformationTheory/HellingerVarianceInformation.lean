/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.HellingerVarianceInformation

open InformationTheory Real

-- Distinct unbiased targets with overlapping laws force positive total variance when h < one.
example {X : Type*} [Fintype X] (p q T : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1)
    (d : (∑ x, p x * T x) ≠ ∑ x, q x * T x)
    (lo : 0 < ∑ x, (√(p x) - √(q x))^2) (hi : (∑ x, (√(p x) - √(q x))^2) < 1) :
    0 < (∑ x, p x * (T x - ∑ j, p j * T j)^2) + ∑ x, q x * (T x - ∑ j, q j * T j)^2 := by
  have bound := (hellinger_variance_information p q T hp hq pn qn).2 lo
  have a := sq_pos_of_ne_zero (sub_ne_zero.mpr d)
  have b : 0 < 1 / (∑ x, (√(p x) - √(q x))^2) - 1 :=
    sub_pos.mpr ((lt_div_iff₀ lo).mpr (by simpa using hi))
  linarith [mul_pos a b]
