/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.SingleCausalProfileLikelihood

/-!
# Tests for profile likelihood of a single causal variant

Concrete checks of `causalLogLik_profile` on two SNPs with LD `S = !![1, 1/2; 1/2, 1]`
and z-scores `Z = !₂[1, 2]`: maximality at `λ = z_c`, the profile value formula,
and the pairwise chi-square difference.
-/

namespace DomainsTest.Biology.StatisticalGenetics.SingleCausalProfileLikelihood

open Matrix WithLp Domains.Biology.StatisticalGenetics.SingleCausalProfileLikelihood

private noncomputable def STest : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1/2; 1/2, 1]

private def ZTest : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]

private lemma hSTest : STest.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    have hstar : star x = x := by simp
    rw [hstar]
    have hEq : x ⬝ᵥ (STest *ᵥ x) = (x 0) ^ 2 + (x 0) * (x 1) + (x 1) ^ 2 := by
      simp [STest, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hEq]
    have hOr : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      simp only [not_or, Decidable.not_not] at h
      apply hx
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    have h1 : 0 ≤ ((x 0) + (x 1)) ^ 2 := sq_nonneg _
    have hEq2 : (x 0) ^ 2 + (x 0) * (x 1) + (x 1) ^ 2
        = (((x 0) + (x 1)) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2) / 2 := by ring
    rw [hEq2]
    rcases hOr with h0 | h1'
    · have hpos : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
      have h3 : 0 ≤ (x 1) ^ 2 := sq_nonneg _
      linarith
    · have hpos : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1'
      have h2 : 0 ≤ (x 0) ^ 2 := sq_nonneg _
      linarith

private lemma hdiagTest : ∀ i, STest i i = 1 := by
  intro i
  fin_cases i <;> rfl

-- Part 1: maximality at λ = z_c for both SNPs, checked at a non-maximizer λ = 0.
example : causalLogLik STest ZTest 0 0 ≤ causalLogLik STest ZTest 0 (ZTest 0) :=
  (causalLogLik_profile STest hSTest hdiagTest ZTest 0).1 0

example : causalLogLik STest ZTest 1 0 ≤ causalLogLik STest ZTest 1 (ZTest 1) :=
  (causalLogLik_profile STest hSTest hdiagTest ZTest 1).1 0

-- Part 2: profile value formula for both SNPs.
example : causalLogLik STest ZTest 0 (ZTest 0) =
    1 / 2 * (-(ofLp ZTest ⬝ᵥ STest⁻¹ *ᵥ ofLp ZTest) + (ZTest 0) ^ 2) -
      1 / 2 * Real.log ((2 * Real.pi) ^ 2 * |STest.det|) :=
  (causalLogLik_profile STest hSTest hdiagTest ZTest 0).2.1

example : causalLogLik STest ZTest 1 (ZTest 1) =
    1 / 2 * (-(ofLp ZTest ⬝ᵥ STest⁻¹ *ᵥ ofLp ZTest) + (ZTest 1) ^ 2) -
      1 / 2 * Real.log ((2 * Real.pi) ^ 2 * |STest.det|) :=
  (causalLogLik_profile STest hSTest hdiagTest ZTest 1).2.1

-- Part 3: pairwise difference reduces to chi-square difference; here 1/2*(1-4) = -3/2.
example : causalLogLik STest ZTest 0 (ZTest 0) - causalLogLik STest ZTest 1 (ZTest 1)
    = 1 / 2 * (((ZTest 0) ^ 2 - (ZTest 1) ^ 2)) :=
  (causalLogLik_profile STest hSTest hdiagTest ZTest 0).2.2 0 1

-- Corollary: with Z = [1, 2], SNP 1 outranks SNP 0 by 3/2.
example : causalLogLik STest ZTest 1 (ZTest 1) - causalLogLik STest ZTest 0 (ZTest 0)
    = 3 / 2 := by
  have h := (causalLogLik_profile STest hSTest hdiagTest ZTest 0).2.2 1 0
  have hz0 : ZTest 0 = (1 : ℝ) := rfl
  have hz1 : ZTest 1 = (2 : ℝ) := rfl
  rw [h, hz0, hz1]
  norm_num

end DomainsTest.Biology.StatisticalGenetics.SingleCausalProfileLikelihood
