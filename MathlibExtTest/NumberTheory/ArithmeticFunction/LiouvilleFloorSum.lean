/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.LiouvilleFloorSum
import Mathlib.Tactic.NormNum.NatSqrt

example : (∑ n ∈ Finset.Ioc 0 24, ArithmeticFunction.liouville n * ((24 / n : ℕ) : ℤ)) = 4 :=
  (ArithmeticFunction.sum_liouville_mul_floor 24).trans (by norm_num)
