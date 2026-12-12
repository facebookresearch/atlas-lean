/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleJUStarThreeIntegrals

/-!
# Oesterlé's (3.4.3): API checks
-/

@[expose] public section

open MetaMathlibExt

#check @norm_oesterleIntegral_le_threeIntegrals

/-- With `Ψ = G = 0` (so `J(U*) = 0`) the hypotheses hold trivially. -/
example := norm_oesterleIntegral_le_threeIntegrals {(1, 1, 1)} (d := 3) (by norm_num) (by simp)
  (M := 1) one_pos (U := 1) le_rfl (σ := 2) one_lt_two (fun _ => 0) (fun _ => 0)
  (fun n _ => by
    simp only [zero_mul, norm_zero, zetaTwoSqCoeffs, LSeries.convolution_def]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  (fun n _ => by
    simp only [zero_mul, norm_zero, LSeries.convolution_def]
    have hb : ∀ k, 0 ≤ reducedFormsCoeffs {(1, 1, 1)} k := fun k =>
      add_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (hb _) (hb _))

#check @MetaMathlibExt.norm_oesterleIntegral_le_threeIntegrals_of_reducedForms
