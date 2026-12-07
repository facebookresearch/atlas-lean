/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasPseudoprimeNatAbsLucasUTwoMulDiv
import MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.Recurrences.DegenerateLucasParameters
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsStrongLucasPseudoprime

/-! # Tests for even-index Lucas pseudoprime quotients

The three parameter alternatives are exercised at prime index seven. A strong Lucas
certificate at 169 provides a Frobenius input for the even-parameter alternative.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 6.5.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasPseudoprimeNatAbsLucasUTwoMulDiv

open MetaMathlibExt

private theorem nondegenerate (L : LucasSequenceParams) (hP : L.p ≠ 0)
    (hD : 0 < L.p ^ 2 - 4 * L.q) : IsNondegenerateLucasPair L.p L.q := by
  refine ⟨L.q_ne_zero, fun α β hsum hprod hfin => ?_⟩
  have h := lucas_degenerate_cases L.p L.q α β hsum hprod (lucasU L) (lucasV L)
    ⟨rfl, rfl, lucasU_add_two L⟩ rfl rfl (lucasV_add_two L) (Or.inr hfin)
  rcases h with hzero | ⟨M, _, hc⟩
  · exact L.q_ne_zero hzero.1
  · rcases hc with ⟨_, _, _, hd⟩ | ⟨_, hp, _, _⟩ | ⟨_, _, _, hd⟩ |
      ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩
    · omega
    · exact hP hp
    · nlinarith [sq_nonneg M]
    · nlinarith [sq_nonneg M]
    · nlinarith [sq_nonneg M]

private theorem odd_parameters_prime : IsLucasPseudoprime ⟨3, -1, by decide⟩ 1699081 := by
  have h := isLucasPseudoprime_natAbs_lucasU_two_mul_div ⟨3, -1, by decide⟩
    (nondegenerate _ (by norm_num) (by norm_num)) (by decide) (by norm_num)
    7 (by decide) (Or.inl ⟨by decide, by decide⟩) (by decide)
    (by intro _ _; decide) (Or.inl (by decide))
  convert h using 1; decide

private theorem four_divides_p_prime : IsLucasPseudoprime ⟨4, -1, by decide⟩ 33489287 := by
  have h := isLucasPseudoprime_natAbs_lucasU_two_mul_div ⟨4, -1, by decide⟩
    (nondegenerate _ (by norm_num) (by norm_num)) (by decide) (by norm_num)
    7 (by decide) (Or.inl ⟨by decide, by decide⟩) (by decide)
    (by intro _ _; decide) (Or.inr (Or.inl ⟨by decide, by decide⟩))
  convert h using 1; decide

private theorem two_mod_four_prime : IsLucasPseudoprime ⟨2, -1, by decide⟩ 40391 := by
  have h := isLucasPseudoprime_natAbs_lucasU_two_mul_div ⟨2, -1, by decide⟩
    (nondegenerate _ (by norm_num) (by norm_num)) (by decide) (by norm_num)
    7 (by decide) (Or.inl ⟨by decide, by decide⟩) (by decide)
    (by intro _ _; decide) (Or.inr (Or.inr ⟨by decide, by decide⟩))
  convert h using 1; decide

private theorem strong_pell_169 : IsStrongLucasPseudoprime ⟨2, -1, by decide⟩ 169 := by
  have hj : jacobiSym ((2 : ℤ) ^ 2 - 4 * (-1)) 169 = 1 := by norm_num
  have hU : (169 : ℤ) ∣ lucasU ⟨2, -1, by decide⟩ 21 := by
    have h := (lucasU_two_mul_and_lucasU_dvd ⟨2, -1, by decide⟩).2.2 7 21 (by decide)
    simpa only [show lucasU ⟨2, -1, by decide⟩ 7 = 169 by decide] using h
  refine ⟨by decide, by decide, by norm_num, by decide, 3, 21, by decide, ?_, Or.inl hU⟩
  simp only [lucasPseudoprimeIndex, hj]
  decide

private theorem frobenius_pell_169 : IsLucasPseudoprime ⟨2, -1, by decide⟩
    (lucasU ⟨2, -1, by decide⟩ 338 / 2).natAbs := by
  have hL : IsNondegenerateLucasPair (2 : ℤ) (-1) :=
    nondegenerate ⟨2, -1, by decide⟩ (by norm_num) (by norm_num)
  have hf := isLucasFrobeniusPseudoprime_of_isStrongLucasPseudoprime
    ⟨2, -1, by decide⟩ hL (Or.inr rfl) 169 (by decide) strong_pell_169
  exact isLucasPseudoprime_natAbs_lucasU_two_mul_div ⟨2, -1, by decide⟩ hL
    (by decide) (by norm_num) 169 (by decide) (Or.inr hf) (by decide)
    (by intro _ _; decide) (Or.inr (Or.inr ⟨by decide, by decide⟩))

end MathlibExtTest.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasPseudoprimeNatAbsLucasUTwoMulDiv
