/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TraceDualOfACubicFiveAdicOrder

open Polynomial MetaMathlibExt

example : letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    Irreducible (X^3-X-2 : ℚ_[5][X]) := by
  obtain ⟨_,H,_⟩ := traceDual_five_adic_order_of_t_cubed_eq_t_add_two_needs_two_generators 1
  exact H
