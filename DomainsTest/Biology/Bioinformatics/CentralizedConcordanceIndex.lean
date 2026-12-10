/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.CentralizedConcordanceIndex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Tests for gene-module concordance

In the three-gene dataset below, genes zero and one both have mean 4; after centering,
gene 1 is −3 times gene 0. Gene two is orthogonal to gene zero after centering. Changing just the second
gene's sample ordering destroys perfect concordance without changing its marginal observations.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Bioinformatics.CentralizedConcordanceIndex

open Matrix MathlibExt.Probability.Statistics
open MathlibExt.Probability.Statistics.CentralizedConcordance
open Domains.Biology.Bioinformatics.CentralizedConcordanceIndex

private def study : Matrix (Fin 3) (Fin 4) ℝ := !![3, 3, 5, 5; 7, 7, 1, 1; 1, 3, 1, 3]

private def observed : GeneModule study 2 := by
  let g : Fin 2 ↪ Fin 3 := ⟨![0, 1], by decide⟩
  refine ⟨g, by decide, by decide, fun i => ?_⟩
  fin_cases i <;> exact ⟨0, 2, by norm_num [study, g]⟩

private def control : GeneModule study 2 := by
  let g : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩
  refine ⟨g, by decide, by decide, fun i => ?_⟩
  fin_cases i
  · exact ⟨0, 2, by norm_num [study, g]⟩
  · exact ⟨0, 1, by norm_num [study, g]⟩

private theorem observed_valid : Admissible observed.profiles := observed.property
private theorem control_valid : Admissible control.profiles := control.property

private theorem opposite : empiricalPearson observed.profiles 1 0 = -1 := by
  have entries : observed.profiles = !![3, 3, 5, 5; 7, 7, 1, 1] := by
    ext i k; fin_cases i <;> fin_cases k <;> rfl
  rw [← gram_eq_pearson observed_valid, entries]
  norm_num [Matrix.mul_apply, transpose_apply, standardized, length, centered, PCA.center,
    PCA.colMean, Fin.sum_univ_succ, Function.swap]

private theorem maximal : cci observed.profiles = 1 := by
  apply (observed.cci_eq_one_iff_reference 0).mpr
  intro i
  fin_cases i
  · change |empiricalPearson observed.profiles 0 0| = 1
    rw [← gram_eq_pearson observed_valid, (gram_properties observed_valid).2.1, abs_one]
  · change |empiricalPearson observed.profiles 1 0| = 1
    rw [opposite, abs_neg, abs_one]

example : empiricalPearson observed.profiles 1 0 = -1 ∧ cci observed.profiles = 1 ∧
    (standardized observed.profiles).rank = 1 :=
  ⟨opposite, maximal, (cci_eq_one_iff_rank observed_valid).mp maximal⟩

example : Matrix.EckartYoungFrobenius.frobSq (standardized observed.profiles) = 2 ∧
    ((toEuclideanLin observed.profiles).singularValues 0 ^ 2 +
      (toEuclideanLin observed.profiles).singularValues 1 ^ 2) /
      Matrix.EckartYoungFrobenius.frobSq observed.profiles = 1 := by
  have h := (cci_eq_one_iff_perfect observed_valid).mp maximal
  exact ⟨(observed.standardized_profiles 0).2.1, (observed.perfect_raw_profiles 0 h).2.2.1⟩

example : PCA.varianceExplained (standardized observed.profiles)ᵀ 1 = 1 :=
  observed.cci_spectral_characterization.2.2.1.symm.trans maximal

example : ∃ a b : ℝ, a ≠ 0 ∧ ∀ k, observed.profiles 1 k = a * observed.profiles 0 k + b :=
  observed.affine_profile_of_perfect_pair 1 0 (by rw [opposite, abs_neg, abs_one])

private theorem control_lt : cci control.profiles < 1 := by
  apply lt_of_le_of_ne (cci_bounds control_valid).2.1
  intro h
  have hp := (control.cci_eq_one_iff_reference 0).mp h 1
  have entries : control.profiles = !![3, 3, 5, 5; 1, 3, 1, 3] := by
    ext i k; fin_cases i <;> fin_cases k <;> rfl
  rw [← gram_eq_pearson control_valid, entries] at hp
  norm_num [Matrix.mul_apply, transpose_apply, standardized, length, centered, PCA.center,
    PCA.colMean, Fin.sum_univ_succ, Function.swap] at hp

private def identityDraw : Fin 2 → Equiv.Perm (Fin 4) := fun _ => Equiv.refl _
private def swapDraw : Fin 2 → Equiv.Perm (Fin 4) := ![Equiv.refl _, Equiv.swap 1 2]

private theorem identity_score : observed.permutationScore identityDraw = 1 := by
  rw [GeneModule.permutationScore_eq_raw]
  exact maximal

private theorem swap_score_lt : observed.permutationScore swapDraw < 1 := by
  rw [GeneModule.permutationScore_eq_raw]
  let G := of fun i k => observed.profiles i (swapDraw i k)
  have hg : Admissible G := by
    refine ⟨by decide, by decide, fun i => ?_⟩
    fin_cases i <;> exact ⟨0, 3, by
      norm_num [G, swapDraw, Equiv.swap_apply_def, GeneModule.profiles, observed, study]⟩
  apply lt_of_le_of_ne (cci_bounds hg).2.1
  intro h
  have hp := (cci_eq_one_iff_perfect hg).mp h 0 1
  rw [← gram_eq_pearson hg] at hp
  norm_num [Matrix.mul_apply, standardized, length, centered, PCA.center, PCA.colMean, G,
    swapDraw, Equiv.swap_apply_def, GeneModule.profiles, observed, study, Fin.sum_univ_succ,
    Function.swap] at hp

-- The identity draw ties the observation and counts; the single-gene swap does not.
example : observed.permutationTailFraction (b := 1) ![identityDraw, swapDraw] = 1 / 2 := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  norm_num [GeneModule.permutationTailFraction, hu, Finset.filter_insert, maximal, identity_score,
    swap_score_lt, not_le.mpr swap_score_lt]

-- For two unequal reference CCIs, the larger score has sample z-score 1 / √2 (not 1).
example : observed.geneSetZScore (b := 0) ![observed, control] = some (1 / Real.sqrt 2) := by
  have h := control_lt
  let c := cci control.profiles
  let d := 1 - (1 + c) / 2
  have hd : 0 < d := by dsimp [d, c]; linarith
  have hc : c - (1 + c) / 2 = -d := by dsimp [d]; ring
  have hsd : Real.sqrt (d ^ 2 + (c - (1 + c) / 2) ^ 2) = Real.sqrt 2 * d := by
    rw [hc, neg_sq, ← two_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hd.le]
  have hne : Real.sqrt 2 * d ≠ 0 := (mul_pos (by positivity) hd).ne'
  have hz : d / (Real.sqrt 2 * d) = 1 / Real.sqrt 2 := by field_simp [hd.ne']
  simp [GeneModule.geneSetZScore, Fin.sum_univ_two, maximal, ← show c = cci control.profiles by rfl,
    ← show d = 1 - (1 + c) / 2 by rfl, hsd, hne, hz]

-- Reusing the same reference gene set gives zero dispersion, not a z-score of zero.
example : observed.geneSetZScore (b := 0) (fun _ => control) = none := by
  simp [GeneModule.geneSetZScore]

end DomainsTest.Biology.Bioinformatics.CentralizedConcordanceIndex
