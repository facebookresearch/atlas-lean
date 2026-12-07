/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsEulerLucasPseudoprimeOfIsStrongLucasPseudoprime

/-! # Tests for strong Lucas pseudoprimes are Euler–Lucas pseudoprimes

The theorem is applied to strong Lucas pseudoprimes from both branches of the strong test
(`N ∣ U_d` and `N ∣ V_{2^r d}`), covering both cases of the Euler–Lucas conclusion:
`(Q/N) = 1` (with `Q = 5` and `Q = 1`) and `(Q/N) = -1` (with `Q = -1`).
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasSequenceDivisibilityIsEulerLucasPseudoprimeOfIsStrongLucasPseudoprime

open MetaMathlibExt

/-- `9` is an Euler–Lucas pseudoprime for `(P, Q) = (1, 5)`: here `(Q/N) = (5/9) = 1`,
from the branch `N ∣ V_{2^r d}` of the strong test with `r < s - 1`. -/
private theorem isEulerLucasPseudoprime_one_five_nine :
    IsEulerLucasPseudoprime ⟨1, 5, by decide⟩ 9 :=
  isEulerLucasPseudoprime_of_isStrongLucasPseudoprime _ _ isStrongLucasPseudoprime_one_five_nine

/-- A corollary for `9`: `9 ∣ U_4`, the `(Q/N) = 1` case of the Euler–Lucas conclusion. -/
private theorem dvd_lucasU_one_five_nine : (9 : ℤ) ∣ lucasU ⟨1, 5, by decide⟩ 4 := by
  have hEL := isEulerLucasPseudoprime_one_five_nine
  have hjQ : jacobiSym (5 : ℤ) 9 = 1 := by norm_num
  have hU := hEL.2.2.2.2.1 hjQ
  have hjD : jacobiSym ((1 : ℤ) ^ 2 - 4 * 5) 9 = 1 := by norm_num
  simp only [lucasPseudoprimeIndex, hjD] at hU
  exact hU

/-- `35 = 5 · 7` is a strong Lucas pseudoprime for `(P, Q) = (6, 1)`: here `D = 32`,
`35 - (D/35) = 36 = 2^2 · 9`, and `35 ∣ U_9`. -/
private theorem isStrongLucasPseudoprime_six_one_35 :
    IsStrongLucasPseudoprime ⟨6, 1, by decide⟩ 35 := by
  have hj : jacobiSym ((6 : ℤ) ^ 2 - 4 * 1) 35 = -1 := by norm_num
  refine ⟨by decide, by norm_num, by norm_num, by decide, 2, 9, by decide, ?_, Or.inl (by decide)⟩
  simp only [lucasPseudoprimeIndex, hj]
  decide

/-- `35` is an Euler–Lucas pseudoprime for `(P, Q) = (6, 1)`: the case `(Q/N) = 1`, from the
branch `N ∣ U_d` of the strong test. -/
private theorem isEulerLucasPseudoprime_six_one_35 :
    IsEulerLucasPseudoprime ⟨6, 1, by decide⟩ 35 :=
  isEulerLucasPseudoprime_of_isStrongLucasPseudoprime _ _ isStrongLucasPseudoprime_six_one_35

/-- A corollary for `35`: `35 ∣ U_18`, the `(Q/N) = 1` case of the Euler–Lucas conclusion. -/
private theorem dvd_lucasU_six_one_35 : (35 : ℤ) ∣ lucasU ⟨6, 1, by decide⟩ 18 := by
  have hEL := isEulerLucasPseudoprime_six_one_35
  have hjQ : jacobiSym (1 : ℤ) 35 = 1 := by norm_num
  have hU := hEL.2.2.2.2.1 hjQ
  have hjD : jacobiSym ((6 : ℤ) ^ 2 - 4 * 1) 35 = -1 := by norm_num
  simp only [lucasPseudoprimeIndex, hjD] at hU
  exact hU

/-- `119 = 7 · 17` is a strong Lucas pseudoprime for `(P, Q) = (3, -1)`: here `D = 13`,
`119 - (D/119) = 120 = 2^3 · 15`, and `119 ∣ V_60`. -/
private theorem isStrongLucasPseudoprime_three_neg_one_119 :
    IsStrongLucasPseudoprime ⟨3, -1, by decide⟩ 119 := by
  have hj : jacobiSym ((3 : ℤ) ^ 2 - 4 * -1) 119 = -1 := by norm_num
  refine ⟨by decide, by norm_num, by norm_num, by decide, 3, 15, by decide, ?_,
    Or.inr ⟨2, by norm_num, by decide +kernel⟩⟩
  simp only [lucasPseudoprimeIndex, hj]
  decide

/-- `119` is an Euler–Lucas pseudoprime for `(P, Q) = (3, -1)`: the case `(Q/N) = -1`, from the
branch `N ∣ V_{2^r d}` of the strong test with `r = s - 1`. -/
private theorem isEulerLucasPseudoprime_three_neg_one_119 :
    IsEulerLucasPseudoprime ⟨3, -1, by decide⟩ 119 :=
  isEulerLucasPseudoprime_of_isStrongLucasPseudoprime _ _ isStrongLucasPseudoprime_three_neg_one_119

/-- A corollary for `119`: `119 ∣ V_60`, the `(Q/N) = -1` case of the Euler–Lucas conclusion. -/
private theorem dvd_lucasV_three_neg_one_119 :
    (119 : ℤ) ∣ lucasV ⟨3, -1, by decide⟩ 60 := by
  have hEL := isEulerLucasPseudoprime_three_neg_one_119
  have hjQ : jacobiSym (-1 : ℤ) 119 = -1 := by norm_num
  have hV := hEL.2.2.2.2.2 hjQ
  have hjD : jacobiSym ((3 : ℤ) ^ 2 - 4 * -1) 119 = -1 := by norm_num
  simp only [lucasPseudoprimeIndex, hjD] at hV
  exact hV

end MathlibExtTest.NumberTheory.Recurrences.LucasSequenceDivisibilityIsEulerLucasPseudoprimeOfIsStrongLucasPseudoprime
