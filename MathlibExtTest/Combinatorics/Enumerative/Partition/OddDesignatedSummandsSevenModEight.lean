/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsSevenModEight
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountFourDissection
import Mathlib.Tactic.NormNum

/-! # The factor eight is sharp on the progression -/

open PowerSeries MetaMathlibExt

private abbrev Jet := ℤ × ℤ × ℤ × ℤ

private noncomputable def jet (F : ℤ⟦X⟧) : Jet := (coeff 0 F, coeff 1 F, coeff 2 F, coeff 3 F)

private def convolution : Jet → Jet → Jet
  | (a, b, c, d), (w, x, y, z) =>
    (a * w, a * x + b * w, a * y + b * x + c * w, a * z + b * y + c * x + d * w)

private lemma jet_mul (F G : ℤ⟦X⟧) : jet (F * G) = convolution (jet F) (jet G) := by
  norm_num [jet, convolution, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]

-- Truncating the integral four-dissection keeps the information lost modulo eight.
private lemma at_fifteen : oddDesignatedSummandsCount 15 = 168 := by
  have hc : coeff 0 (pentagonalSeries ℤ) = 1 := by
    rw [← qEulerProduct_one, coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct (by decide)]
  have jets : jet (qEulerProduct 1) = (1, -1, -1, 0) ∧ jet (qEulerProduct 3) = (1, 0, 0, -1) ∧
      jet (qEulerProduct 4) = (1, 0, 0, 0) ∧ jet (qEulerProduct 6) = (1, 0, 0, 0) := by
    norm_num [jet, qEulerProduct_eq_expand, coeff_expand, hc, coeff_pentagonalSeries_one,
      coeff_pentagonalSeries_two, coeff_pentagonalSeries_three]
  obtain ⟨j₁, j₃, j₄, j₆⟩ := jets
  have j : jet (4 : ℤ⟦X⟧) = (4, 0, 0, 0) := by
    change jet (C (4 : ℤ)) = _
    norm_num only [jet, coeff_C, ite_true, ite_false]
  have h := congrArg jet oddDesignatedSummandsCount_four_dissection.2.2.2
  simp only [show ∀ f : ℤ⟦X⟧, f ^ 4 = f ^ 2 * f ^ 2 by intro f; ring,
    pow_two, jet_mul, j₁, j₃, j₄, j₆, j] at h
  norm_num [jet, convolution, oddDesignatedSummandsCount_three] at h
  omega

example : (∀ n, oddDesignatedSummandsCount (8 * n + 7) ≡ 0 [ZMOD 8]) ∧
    ¬ ∀ n, oddDesignatedSummandsCount (8 * n + 7) ≡ 0 [ZMOD 16] := by
  refine ⟨oddDesignatedSummandsCount_eight_mul_add_seven, fun h ↦ ?_⟩
  have hf : oddDesignatedSummandsCount 15 ≡ 0 [ZMOD 16] := h 1
  rw [at_fifteen] at hf
  exact (by decide : ¬ (168 : ℤ) ≡ 0 [ZMOD 16]) hf
