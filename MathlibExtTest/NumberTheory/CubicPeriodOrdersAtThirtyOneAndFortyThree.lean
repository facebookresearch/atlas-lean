/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CubicPeriodOrdersAtThirtyOneAndFortyThree

open MetaMathlibExt Polynomial

example {K : Type*} [Field K] [CharZero K] {u : K} (h : IsPrimitiveRoot u 31) :
    let η := (((List.range 31).filter fun j ↦ j ^ 10 % 31 = 1).map (u^·)).sum
    minpoly ℚ η = X^3 + X^2 - 10*X - 8 :=
  (cubic_period_orders_at_thirty_one_and_forty_three (Or.inl rfl) h).1

example {K : Type*} [Field K] [CharZero K] {u : K} (h : IsPrimitiveRoot u 43) :
    let η (k : ℕ) := (((List.range 43).filter fun j ↦ j ^ 14 % 43 = k).map (u^·)).sum
    (Algebra.adjoin ℤ {η 1}).toSubring.toAddSubgroup.relIndex
      (AddSubgroup.closure {η 1,η 36,η 6}) = 2 :=
  (cubic_period_orders_at_thirty_one_and_forty_three (Or.inr rfl) h).2.2
