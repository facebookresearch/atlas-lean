/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesIsUniversalLinearDFormChernick
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests of Chernick-type universal forms

The examples cover discriminants congruent to zero and one modulo four, a negative
discriminant, and both Jacobi signs. The negative-discriminant form gives a new
$D$-Carmichael number at a negative integer parameter.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 5.
-/

namespace MathlibExtTest.NumberTheory.AbsoluteLucasPseudoprimesIsUniversalLinearDFormChernick

open MetaMathlibExt

private theorem seed {D : ℤ} (hd : D % 4 = 0 ∨ D % 4 = 1)
    (hc : IsCoprime D (595 : ℤ))
    (h₅ : jacobiSym D 5 = -1) (h₇ : jacobiSym D 7 = 1) (h₁₇ : jacobiSym D 17 = -1) :
    IsDCarmichael D 595 := by
  have cc := hc
  change IsCoprime D (↑(5 * 7 * 17) : ℤ) at cc
  simp only [IsCoprime.mul_right_iff] at cc
  have js : jacobiSym D 595 = 1 := by
    change jacobiSym D (5 * 7 * 17) = 1
    rw [jacobiSym.mul_right' D (by decide) (by decide),
      jacobiSym.mul_right' D (by decide) (by decide), h₅, h₇, h₁₇]
    norm_num
  refine ⟨hd, by decide, by decide, by norm_num, hc, ?_⟩
  intro s _ hdisc hQ
  change IsCoprime s.q (↑(5 * 7 * 17) : ℤ) at hQ
  simp only [IsCoprime.mul_right_iff] at hQ
  have d₅ := threeQR_isDCarmichael_iff.dvd_lucas_of_local_order_dvd
    (p := 5) (n := 594) (by decide) (by decide) cc.1.1 s hdisc hQ.1.1 (by
      rw [h₅]; norm_num)
  have d₇ := threeQR_isDCarmichael_iff.dvd_lucas_of_local_order_dvd
    (p := 7) (n := 594) (by decide) (by decide) cc.1.2 s hdisc hQ.1.2 (by
      rw [h₇]; norm_num)
  have d₁₇ := threeQR_isDCarmichael_iff.dvd_lucas_of_local_order_dvd
    (p := 17) (n := 594) (by decide) (by decide) cc.2 s hdisc hQ.2 (by
      rw [h₁₇]; norm_num)
  have cp : IsCoprime (5 * 7 : ℤ) 17 := by norm_num
  have cp' : IsCoprime (5 : ℤ) 7 := by norm_num
  have hh := cp.mul_dvd (cp'.mul_dvd d₅ d₇) d₁₇
  simpa [js] using hh

public theorem negative_form :
    IsUniversalLinearDForm (-3) [-1, 1, -1] [(-9, 5), (-9, 7), (-27, 17)] := by
  have hc : IsDCarmichael (-3) 595 := seed (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h := isUniversalLinearDForm_chernick (D := -3) (p₁ := 5) (p₂ := 7) (p₃ := 17)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc
    (g := 6) (c₁ := 1) (c₂ := 1) (c₃ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1 <;> norm_num

public theorem odd_discriminant_form :
    IsUniversalLinearDForm 37 [-1, 1, -1] [(111, 5), (111, 7), (333, 17)] := by
  have hc : IsDCarmichael 37 595 := seed (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h := isUniversalLinearDForm_chernick (D := 37) (p₁ := 5) (p₂ := 7) (p₃ := 17)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc
    (g := 6) (c₁ := 1) (c₂ := 1) (c₃ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1 <;> norm_num

public theorem even_discriminant_form :
    IsUniversalLinearDForm 88 [-1, 1, -1] [(264, 5), (264, 7), (792, 17)] := by
  have hc : IsDCarmichael 88 595 := seed (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h := isUniversalLinearDForm_chernick (D := 88) (p₁ := 5) (p₂ := 7) (p₃ := 17)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc
    (g := 6) (c₁ := 1) (c₂ := 1) (c₃ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1 <;> norm_num

public theorem negative_parameter :
    IsDCarmichael (-3) 644221 ∧
      ((644221 : ℕ).primeFactorsList.map fun p => jacobiSym (-3) p) = [-1, 1, -1] := by
  have h := negative_form.2.2 (-6) (by
    intro ab hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl <;> norm_num)
  convert h using 1 <;> norm_num

end MathlibExtTest.NumberTheory.AbsoluteLucasPseudoprimesIsUniversalLinearDFormChernick
