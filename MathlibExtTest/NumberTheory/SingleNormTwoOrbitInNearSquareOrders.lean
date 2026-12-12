/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SingleNormTwoOrbitInNearSquareOrders

open MetaMathlibExt

example (m a b : ℤ) (M : 2 ≤ m) (A : 0 < a) (B : 0 < b)
    (E : a ^ 2 - (m ^ 2 - 2) * b ^ 2 = 1) : m ≤ b :=
  (the_single_norm_two_orbit_in_the_orders_of_radicand_m_squared_minus_two m M).2.2.2 a b A B E
