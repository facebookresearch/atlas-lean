/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinConvolutionIdentity

/-! Tests for `MathlibExt.NumberTheory.ModularForms.RankinConvolutionIdentity`. -/

namespace RankinConvolutionIdentityTest

#check @MetaMathlibExt.rankin_identity_of_one_lt_re

open MetaMathlibExt UpperHalfPlane
open scoped Real

-- The pairing of Ogg's identity is the Petersson product with the arguments in the order `g, f`.
example {N : ℕ} [NeZero N] {k : ℤ} (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    rankinPetersson f g = CuspForm.petersson g f :=
  rankinPetersson_eq f g

-- At level one only `d = 1` divides `N`, with `μ(1) = 1`: at `s = 2` the right side of Ogg's
-- identity is `(4π)^{k-1}/2 · (I⁰_1(2) - P/2 + P)`, with `P = petersson g f`.
example {k : ℤ} (hk : 0 ≤ k) (f g : CuspForm (CongruenceSubgroup.Gamma0 1) k) :
    ((2 * π / Real.sqrt ((1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-(2 * 2 : ℂ)) * Complex.Gamma 2 *
      Complex.Gamma (2 + k - 1) *
      (LSeries (fun n => (1 : DirichletCharacter ℂ 1) n) (2 * 2) *
        ∑' n : ℕ, (qExpansion 1 f).coeff n *
          starRingEnd ℂ ((qExpansion 1 g).coeff n) *
          (n : ℂ) ^ (-(2 + k - 1 : ℂ))) =
      (4 * (π : ℂ)) ^ (k - 1) / 2 *
        (rankinEpsteinIntegral f g 1 2 - CuspForm.petersson g f / 2 + CuspForm.petersson g f) := by
  have h := rankin_identity_of_one_lt_re (N := 1) one_pos hk f g (s := 2) (by norm_num)
  rw [rankinPetersson_eq] at h
  refine h.trans ?_
  simp only [Nat.divisors_one, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, Nat.cast_one, Complex.one_cpow, one_mul]
  ring

-- The continuation at level one and `s = 2`: `(2π)^{-4} Γ(2) Γ(k + 1) L(2)` is
-- `(4π)^{k-1}/2 · (I⁰_1(2) - P/2 - P/(1 - 2)) = (4π)^{k-1}/2 · (I⁰_1(2) + P/2)`, with
-- `P = petersson g f`. Both pole terms of `rankinConvolutionCont` enter with their signs.
example {k : ℤ} (hk : 1 ≤ k) (f g : CuspForm (CongruenceSubgroup.Gamma0 1) k) :
    ((2 * π / Real.sqrt ((1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-(2 * 2 : ℂ)) * Complex.Gamma 2 *
      Complex.Gamma (2 + k - 1) * rankinConvolutionCont 1 f g 2 =
      (4 * (π : ℂ)) ^ (k - 1) / 2 *
        (rankinEpsteinIntegral f g 1 2 + CuspForm.petersson g f / 2) := by
  have h := rankinConvolutionCont_identity (N := 1) one_pos hk f g (s := 2)
    (ne_neg_natCast_of_one_lt_re (by norm_num))
  rw [rankinPetersson_eq] at h
  refine h.trans ?_
  simp only [Nat.divisors_one, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, Nat.cast_one, Complex.one_cpow, one_mul]
  ring

end RankinConvolutionIdentityTest
