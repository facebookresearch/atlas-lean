/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicClassOfOrderNineAtMinus199

open MetaMathlibExt NumberField Module Ideal
open scoped nonZeroDivisors

example {K : Type*} [Field K] [NumberField K] (h : finrank ℚ K = 2) (w : 𝓞 K)
    (W : w ^ 2 = w - 50) : ∃ p : (Ideal (𝓞 K))⁰, p.val=span ({2,w}:Set (𝓞 K)) ∧
      orderOf (ClassGroup.mk0 p)=9 := by
  obtain ⟨p,_,_,P,_,_,_,_,_,_,H,_,_,_,_⟩ :=
    the_dyadic_prime_class_of_order_nine_at_discriminant_minus_one_hundred_ninety_nine h w W
  exact ⟨p,P,H⟩
