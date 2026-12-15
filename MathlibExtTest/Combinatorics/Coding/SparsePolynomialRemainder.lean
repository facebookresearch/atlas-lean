/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.SparsePolynomialRemainder
import Mathlib.Tactic.NormNum

/-!
# A sparse polynomial with a forty-one-bit exponent

Over the rationals, reduce $3X^{2^{40}+1}+2$ modulo $X+1$. The exponent is odd, so evaluation
at $-1$ gives the constant remainder $-1$. The binary powering loop uses 41 squarings and two
extra multiplications; the constant term needs neither operation.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

open MathlibExt.Combinatorics.Coding.SparsePolynomialRemainder Polynomial

namespace SparsePolynomialRemainderTest

private abbrev e : ℕ := 2 ^ 40 + 1
private noncomputable abbrev f : ℚ[X] := X - C (-1 : ℚ)
private abbrev terms : List (ℕ × ℚ) := [(e, 3), (0, 2)]

private lemma huge_power : (power f e).1 = -1 := by
  rw [(power_spec f e).1, modByMonic_X_sub_C_eq_C_eval, eval_pow, eval_X]
  have hodd : Odd e := ⟨2 ^ 39, by decide⟩
  rw [hodd.neg_one_pow]; simp

example : (reduce f terms).1 = -1 ∧ (reduce f terms).2 = 43 := by
  have h₀ : (power f 0).1 = 1 := by
    rw [(power_spec f 0).1, pow_zero, modByMonic_X_sub_C_eq_C_eval]; simp
  constructor
  · simp [reduce, huge_power, h₀, smul_eq_C_mul]
    rw [← map_neg, ← map_add]
    norm_num
  · simp only [reduce, (power_spec f e).2, (power_spec f 0).2]
    decide +kernel

example : (reduce f terms).1.degree < f.degree ∧
    EuclideanDomain.gcd f (reduce f terms).1 = EuclideanDomain.gcd f (denote terms) := by
  have hs := reduce_spec (monic_X_sub_C (-1 : ℚ)) terms (D := e) (by simp [terms])
  exact ⟨hs.2.1, hs.2.2.1⟩

end SparsePolynomialRemainderTest
