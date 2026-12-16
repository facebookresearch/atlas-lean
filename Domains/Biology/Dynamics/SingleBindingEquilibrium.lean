/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Closed-form complex concentration of a single binding equilibrium

Quasi-steady state of `A + B ⇌ C`: at equilibrium the complex concentration is the unique
root of a quadratic in `[0, min A_T B_T]`, given in closed form.

This module defines `complexConc`, the closed-form equilibrium complex concentration, and
proves `existsUnique_complex`: it satisfies the equilibrium relation and the quadratic
equation, lies in `[0, min A_T B_T]`, and is the unique root of the quadratic there.

Source: W. Halter, R. M. Murray and F. Allgöwer, "Analysis of primitive genetic interactions
for the design of a genetic signal differentiator", Synthetic Biology (2019), Section 3.2,
Equations (8)-(13) and Proposition 1, https://doi.org/10.1093/synbio/ysz015, PMCID PMC7445770.
-/

@[expose] public section

namespace WantedExt.Biology.SingleBindingEquilibriumWanted

/-- The closed-form equilibrium complex concentration for totals `A_T`, `B_T` and dissociation
constant `K`: `(A_T + B_T + K - √((A_T + B_T + K)^2 - 4 * A_T * B_T)) / 2`. -/
noncomputable def complexConc (A_T B_T K : ℝ) : ℝ :=
  (A_T + B_T + K - Real.sqrt ((A_T + B_T + K)^2 - 4 * A_T * B_T)) / 2

private theorem disc_nonneg (A_T B_T K : ℝ) (hA : 0 ≤ A_T) (hB : 0 ≤ B_T)
    (hK : 0 ≤ K) : 0 ≤ (A_T + B_T + K)^2 - 4 * A_T * B_T := by
  nlinarith [sq_nonneg (A_T - B_T), sq_nonneg K, mul_nonneg hA hK, mul_nonneg hB hK]

private theorem sqrt_le_sum (A_T B_T K : ℝ) (hA : 0 ≤ A_T) (hB : 0 ≤ B_T)
    (hK : 0 ≤ K) :
    Real.sqrt ((A_T + B_T + K)^2 - 4 * A_T * B_T) ≤ A_T + B_T + K := by
  have hS : 0 ≤ A_T + B_T + K := by linarith
  have hle : (A_T + B_T + K)^2 - 4 * A_T * B_T ≤ (A_T + B_T + K)^2 := by
    have hAB : 0 ≤ A_T * B_T := mul_nonneg hA hB
    linarith
  calc Real.sqrt ((A_T + B_T + K)^2 - 4 * A_T * B_T)
      ≤ Real.sqrt ((A_T + B_T + K)^2) := Real.sqrt_le_sqrt hle
    _ = A_T + B_T + K := Real.sqrt_sq hS

private theorem sum_sub_two_min_le_sqrt (A_T B_T K : ℝ) (hA : 0 ≤ A_T)
    (hB : 0 ≤ B_T) (hK : 0 ≤ K) :
    A_T + B_T + K - 2 * min A_T B_T
      ≤ Real.sqrt ((A_T + B_T + K)^2 - 4 * A_T * B_T) := by
  have h0 : 0 ≤ A_T + B_T + K - 2 * min A_T B_T := by
    have h1 : min A_T B_T ≤ A_T := min_le_left _ _
    have h2 : min A_T B_T ≤ B_T := min_le_right _ _
    linarith
  have h1 : (A_T + B_T + K - 2 * min A_T B_T)^2
      ≤ (A_T + B_T + K)^2 - 4 * A_T * B_T := by
    rcases le_total A_T B_T with h | h
    · rw [min_eq_left h]
      nlinarith [mul_nonneg hA hK]
    · rw [min_eq_right h]
      nlinarith [mul_nonneg hB hK]
  calc A_T + B_T + K - 2 * min A_T B_T
      = Real.sqrt ((A_T + B_T + K - 2 * min A_T B_T)^2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt ((A_T + B_T + K)^2 - 4 * A_T * B_T) := Real.sqrt_le_sqrt h1

private theorem complexConc_quad (A_T B_T K : ℝ) (hA : 0 ≤ A_T) (hB : 0 ≤ B_T)
    (hK : 0 ≤ K) :
    (complexConc A_T B_T K)^2 - (A_T + B_T + K) * complexConc A_T B_T K
      + A_T * B_T = 0 := by
  have hsq : (Real.sqrt ((A_T + B_T + K)^2 - 4 * A_T * B_T))^2
      = (A_T + B_T + K)^2 - 4 * A_T * B_T :=
    Real.sq_sqrt (disc_nonneg A_T B_T K hA hB hK)
  unfold complexConc
  linear_combination hsq / 4

private theorem complexConc_nonneg (A_T B_T K : ℝ) (hA : 0 ≤ A_T) (hB : 0 ≤ B_T)
    (hK : 0 ≤ K) : 0 ≤ complexConc A_T B_T K := by
  have h := sqrt_le_sum A_T B_T K hA hB hK
  unfold complexConc
  linarith

private theorem complexConc_le_min (A_T B_T K : ℝ) (hA : 0 ≤ A_T) (hB : 0 ≤ B_T)
    (hK : 0 ≤ K) : complexConc A_T B_T K ≤ min A_T B_T := by
  have h := sum_sub_two_min_le_sqrt A_T B_T K hA hB hK
  unfold complexConc
  linarith

private theorem complexConc_unique (A_T B_T K C : ℝ) (hA : 0 ≤ A_T) (hB : 0 ≤ B_T)
    (hK : 0 < K) (hmin : C ≤ min A_T B_T)
    (hC : C ^ 2 - (A_T + B_T + K) * C + A_T * B_T = 0) :
    C = complexConc A_T B_T K := by
  have hstar := complexConc_quad A_T B_T K hA hB hK.le
  have hstar_le := complexConc_le_min A_T B_T K hA hB hK.le
  have h2min : 2 * min A_T B_T < A_T + B_T + K := by
    have h1 : min A_T B_T ≤ A_T := min_le_left _ _
    have h2 : min A_T B_T ≤ B_T := min_le_right _ _
    linarith
  have hfactor : (C - complexConc A_T B_T K)
      * (C + complexConc A_T B_T K - (A_T + B_T + K)) = 0 := by
    linear_combination hC - hstar
  rcases mul_eq_zero.mp hfactor with h | h
  · linarith
  · exfalso
    have hsum : C + complexConc A_T B_T K = A_T + B_T + K := by linarith
    linarith

/-- **Quasi-steady state of a single binding equilibrium** (Halter–Murray–Allgöwer 2019,
Section 3.2, Proposition 1): two species `A` and `B` form a complex `C = A:B` by the reversible
reaction `A + B ⇌ C` with association and dissociation rates `kPos, kNeg > 0` and dissociation
constant `K = kNeg / kPos`. Mass conservation fixes the totals `A_T = A + C` and `B_T = B + C`;
in cell-free transcription-translation models this covers RNA-polymerase/sigma-factor
holoenzyme formation, holoenzyme/constitutive-promoter binding, and ribosome/mRNA binding, all
assumed fast compared with elongation. At equilibrium `A * B = K * C`, and with the free
concentrations `A = A_T - C`, `B = B_T - C`, the complex concentration is the unique root of
`C^2 - (A_T + B_T + K) * C + A_T * B_T = 0` in `[0, min A_T B_T]`, namely
`complexConc A_T B_T K`. The nonnegativity hypotheses `0 ≤ A_T` and `0 ≤ B_T` are the source's
standing assumption that totals are concentrations.

Source: W. Halter, R. M. Murray and F. Allgöwer, "Analysis of primitive genetic interactions
for the design of a genetic signal differentiator", Synthetic Biology (2019), Section 3.2,
Equations (8)-(13) and Proposition 1, https://doi.org/10.1093/synbio/ysz015, PMCID PMC7445770. -/
public theorem existsUnique_complex
    (kPos kNeg K A_T B_T : ℝ)
    (hkPos : 0 < kPos) (hkNeg : 0 < kNeg)
    (hK : K = kNeg / kPos)
    (hA : 0 ≤ A_T) (hB : 0 ≤ B_T) :
    (A_T - complexConc A_T B_T K) * (B_T - complexConc A_T B_T K)
      = K * complexConc A_T B_T K ∧
    (complexConc A_T B_T K)^2 - (A_T + B_T + K) * complexConc A_T B_T K
      + A_T * B_T = 0 ∧
    0 ≤ complexConc A_T B_T K ∧
    complexConc A_T B_T K ≤ min A_T B_T ∧
    (∀ C, 0 ≤ C → C ≤ min A_T B_T →
      C^2 - (A_T + B_T + K) * C + A_T * B_T = 0 → C = complexConc A_T B_T K)
    := by
  have hKpos : 0 < K := by
    rw [hK]
    exact div_pos hkNeg hkPos
  have hquad := complexConc_quad A_T B_T K hA hB hKpos.le
  have hnn := complexConc_nonneg A_T B_T K hA hB hKpos.le
  have hle := complexConc_le_min A_T B_T K hA hB hKpos.le
  refine ⟨?_, hquad, hnn, hle, ?_⟩
  · linear_combination hquad
  · intro C _ hmin hC
    exact complexConc_unique A_T B_T K C hA hB hKpos hmin hC

end WantedExt.Biology.SingleBindingEquilibriumWanted
