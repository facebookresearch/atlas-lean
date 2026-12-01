/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Basic

/-! # Certified results of real interval arithmetic -/

public section

open scoped Pointwise

namespace NonemptyInterval

/-- **Certified interval results.** For two nonempty, closed and bounded real intervals `X` and
`Y` (given by real endpoints), this record contains a sum, difference, product, and a quotient
available only with a proof that `0 ∉ Y`.
Their carriers are the corresponding pointwise set operations. The record also specifies the
endpoint formulas for sum, difference, and product, and the reciprocal formula for quotient. -/
structure RealArithmeticResult (X Y : NonemptyInterval ℝ) where
  /-- The sum interval. -/
  sum : NonemptyInterval ℝ
  /-- The difference interval. -/
  difference : NonemptyInterval ℝ
  /-- The product interval. -/
  product : NonemptyInterval ℝ
  /-- The quotient interval, available only when the denominator interval excludes zero. -/
  quotient : 0 ∉ (Y : Set ℝ) → NonemptyInterval ℝ
  /-- The sum interval consists of all pairwise sums. -/
  sum_set : (sum : Set ℝ) = (X : Set ℝ) + (Y : Set ℝ)
  /-- The difference interval consists of all pairwise differences. -/
  difference_set : (difference : Set ℝ) = (X : Set ℝ) - (Y : Set ℝ)
  /-- The product interval consists of all pairwise products. -/
  product_set : (product : Set ℝ) = (X : Set ℝ) * (Y : Set ℝ)
  /-- The quotient interval consists of all pairwise quotients when `0 ∉ Y`. -/
  quotient_set (h : 0 ∉ (Y : Set ℝ)) : (quotient h : Set ℝ) = (X : Set ℝ) / (Y : Set ℝ)
  /-- The sum interval adds lower to lower and upper to upper. -/
  sum_endpoints : sum.toProd = (X.fst + Y.fst, X.snd + Y.snd)
  /-- The difference interval subtracts upper from lower and lower from upper. -/
  difference_endpoints : difference.toProd = (X.fst - Y.snd, X.snd - Y.fst)
  /-- The product endpoints are the minimum and maximum of the four corner products. -/
  product_endpoints : product.toProd =
    (min (min (X.fst * Y.fst) (X.fst * Y.snd)) (min (X.snd * Y.fst) (X.snd * Y.snd)),
     max (max (X.fst * Y.fst) (X.fst * Y.snd)) (max (X.snd * Y.fst) (X.snd * Y.snd)))
  /-- When `0 ∉ Y`, the quotient interval is the pointwise product with the interval of
  reciprocals of `Y`, with its endpoints in reverse order. -/
  quotient_reciprocal (h : 0 ∉ (Y : Set ℝ)) :
    (quotient h : Set ℝ) = (X : Set ℝ) * Set.Icc Y.snd⁻¹ Y.fst⁻¹

end NonemptyInterval
