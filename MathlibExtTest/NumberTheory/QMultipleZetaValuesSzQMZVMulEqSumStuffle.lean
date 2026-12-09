/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QMultipleZetaValuesSzQMZVMulEqSumStuffle

/-!
# Tests for the stuffle product formula for Schlesinger–Zudilin qMZVs

Concrete instances of `MetaMathlibExt.szQMZV_mul_eq_sum_stuffle`: the product of two
singleton values, exercising the left, right and diagonal branches of the quasi-shuffle
recursion; a product exercising nested recursion; and the degenerate case of the empty
index.
-/

namespace MathlibExtTest.NumberTheory.QMultipleZetaValuesSzQMZVMulEqSumStuffle

open MetaMathlibExt

/-- **Stuffle product of the singleton indices `[1]` and `[2]`.** The stuffle product
`[1] ∗ [2]` has the three terms `[1, 2]`, `[2, 1]` and `[3]`. -/
public theorem szQMZV_singleton_one_mul_singleton_two :
    szQMZV [1] * szQMZV [2] =
      szQMZV [1, 2] + (szQMZV [2, 1] + szQMZV [3]) := by
  have h := szQMZV_mul_eq_sum_stuffle [1] [2] (by decide) (by decide)
  simpa [quasiShuffle] using h

/-- **Stuffle product of `[1, 1]` and `[2]`.** The stuffle product `[1, 1] ∗ [2]` has the
five terms `[1, 1, 2]`, `[1, 2, 1]`, `[1, 3]`, `[2, 1, 1]` and `[3, 1]`. -/
public theorem szQMZV_pair_mul_singleton :
    szQMZV [1, 1] * szQMZV [2] =
      szQMZV [1, 1, 2] + (szQMZV [1, 2, 1] + (szQMZV [1, 3] +
        (szQMZV [2, 1, 1] + szQMZV [3, 1]))) := by
  have h := szQMZV_mul_eq_sum_stuffle [1, 1] [2] (by decide) (by decide)
  simpa [quasiShuffle] using h

/-- **Stuffle product with the empty index.** The stuffle product `[] ∗ [2]` is the single
term `[2]`. -/
public theorem szQMZV_nil_mul_singleton :
    szQMZV [] * szQMZV [2] = szQMZV [2] := by
  have h := szQMZV_mul_eq_sum_stuffle [] [2] (by decide) (by decide)
  simpa [quasiShuffle] using h

end MathlibExtTest.NumberTheory.QMultipleZetaValuesSzQMZVMulEqSumStuffle
