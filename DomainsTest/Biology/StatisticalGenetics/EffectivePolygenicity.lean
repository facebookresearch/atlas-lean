/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.EffectivePolygenicity

/-!
# Tests for `Domains.Biology.StatisticalGenetics.EffectivePolygenicity`

* The conventions of the definition: the zero measure gives `M_e = 0`.
* A point mass at the effects `(1, 1)` with no LD: kurtosis `1`, so `M_e = 6 = 3 M`.
* A law with the moments of a normal law up to order four, `threePoint a`: `±a` with weight
  `1/6` each and `0` with weight `2/3`, of variance `a² / 3` and fourth moment `a⁴ / 3`.
* Two uncorrelated standardized SNPs (a `4 × 2` genotype matrix) with variances `3` and `12`:
  `M_e = 25/17`, while `2 / meanLDScore X = 2`; with equal variances `M_e = 2`.
* Without LD, equal variances give `M_e = M`, and the bound on discoverable heritability for
  the variances `3` and `12` at the threshold `100` is `51/500`.
-/

@[expose] public section

open MeasureTheory Matrix MathlibExt.Biology.StatisticalGenetics.LDScore
  MathlibExt.Biology.StatisticalGenetics.LDScoreInflation
  Domains.Biology.StatisticalGenetics.EffectivePolygenicity
open scoped ENNReal

namespace DomainsTest.Biology.StatisticalGenetics.EffectivePolygenicity

/-! ### The definition -/

-- The zero measure: every integral is `0`, so `M_e = 0` by the convention for quotients.
example (R : Matrix (Fin 3) (Fin 3) ℝ) : effectiveNumber (0 : Measure (Fin 3 → ℝ)) R = 0 := by
  simp [effectiveNumber]

-- A point mass at the effects `(1, 1)` with no LD: `E(β⁴) = E(β²) = 1`, so the kurtosis is `1`
-- and `M_e = 3 M = 6`.
example : effectiveNumber (Measure.dirac ![1, 1]) 1 = 6 := by
  rw [effectiveNumber_one]
  simp [integral_dirac, Fin.sum_univ_two]
  norm_num

/-! ### A law with the moments of a normal law up to order four -/

/-- The law with atoms `-a`, `0` and `a` of weights `1/6`, `2/3` and `1/6`. -/
noncomputable def threePoint (a : ℝ) : Measure ℝ :=
  (6⁻¹ : ℝ≥0∞) • (Measure.dirac (-a) + (4 : ℝ≥0∞) • Measure.dirac 0 + Measure.dirac a)

instance (a : ℝ) : IsProbabilityMeasure (threePoint a) := ⟨by
  simp only [threePoint, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [show (1 + 4 + 1 : ℝ≥0∞) = 6 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

theorem integrable_threePoint (a : ℝ) (f : ℝ → ℝ) : Integrable f (threePoint a) := by
  refine Integrable.smul_measure ?_ (by simp)
  refine ((integrable_dirac (by simp)).add_measure ?_).add_measure (integrable_dirac (by simp))
  exact (integrable_dirac (by simp)).smul_measure (by simp)

theorem integral_threePoint (a : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂threePoint a = (f (-a) + 4 * f 0 + f a) / 6 := by
  rw [threePoint, integral_smul_measure,
    integral_add_measure (((integrable_dirac (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp)))) (integrable_dirac (by simp)),
    integral_add_measure (integrable_dirac (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac]
  simp
  ring

theorem threePoint_mean (a : ℝ) : ∫ x, x ∂threePoint a = 0 := by
  rw [integral_threePoint]
  ring

theorem threePoint_sq (a : ℝ) : ∫ x, x ^ 2 ∂threePoint a = a ^ 2 / 3 := by
  rw [integral_threePoint]
  ring

theorem threePoint_four (a : ℝ) : ∫ x, x ^ 4 ∂threePoint a = 3 * (a ^ 2 / 3) ^ 2 := by
  rw [integral_threePoint]
  ring

/-! ### Two uncorrelated standardized SNPs -/

/-- Four individuals at two SNPs, with standardized and uncorrelated columns. -/
def X : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 1;
     1, -1;
     -1, 1;
     -1, -1]

theorem X_isStandardized : IsStandardized X := by
  intro k
  fin_cases k <;> simp [X, Fin.sum_univ_four] <;> norm_num

theorem X_uncorr : ∑ n, X n 0 * X n 1 = 0 := by
  simp [X, Fin.sum_univ_four]

/-- Effects with the moments of normal laws of variances `3` and `12`. -/
noncomputable def ν : Fin 2 → Measure ℝ := fun i => threePoint (![3, 6] i)

instance (i : Fin 2) : IsProbabilityMeasure (ν i) := by
  unfold ν
  infer_instance

-- Unequal variances `3` and `12 = 4 * 3`: `M_e = 25/17`, while the number of SNPs divided by
-- the mean LD score is `2`.
example : effectiveNumber (Measure.pi ν) (Matrix.of (ldCorr X)) = 25 / 17 ∧
    2 / meanLDScore X = 2 :=
  effectiveNumber_pi_ldCorr_two (fun i => integrable_threePoint _ _)
    (fun i => threePoint_mean _) (c := 3) (by norm_num)
    (by simp [threePoint_sq]; norm_num) (by simp [threePoint_sq]; norm_num)
    (by simp [threePoint_four]; norm_num) (by simp [threePoint_four]; norm_num)
    X_isStandardized (by norm_num) X_uncorr

-- Equal variances `3`: `M_e` is the number of SNPs divided by the mean LD score, here `2`.
example : effectiveNumber (Measure.pi fun _ : Fin 2 => threePoint 3) (Matrix.of (ldCorr X)) =
    2 := by
  rw [effectiveNumber_pi_ldCorr (fun _ => integrable_threePoint _ _) (fun _ => threePoint_mean _)
    (fun _ => threePoint_sq 3) (fun _ => threePoint_four 3) X_isStandardized (by norm_num)
    (c := 3 ^ 2 / 3) (by norm_num) (fun _ => rfl)]
  simp [meanLDScore, ldScore, ldCorr, X, Fin.sum_univ_two, Fin.sum_univ_four]
  norm_num

/-! ### No LD -/

-- Equal nonzero variances and no LD: `M_e = M`.
example : effectiveNumber (Measure.pi fun _ : Fin 3 => threePoint 3) 1 = 3 := by
  have h := (effectiveNumber_pi_one (ν := fun _ : Fin 3 => threePoint 3)
    (fun _ => integrable_threePoint 3 _)
    (fun _ => threePoint_mean 3) (fun _ => threePoint_sq 3) (fun _ => threePoint_four 3)).2.2
    (3 ^ 2 / 3) (by norm_num) (fun _ => rfl)
  simpa using h

-- The variances `3` and `12` with no LD give `M_e = (3 + 12)² / (3² + 12²) = 25/17`, and the
-- bound on discoverable heritability at the threshold `T = 100` is
-- `h² / (M_e T) = 15 / (25/17 * 100) = 51/500`.
example :
    (∑ i, ![3, 12] i *
        (Measure.pi ν).real {b | 100 < ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ b) i ^ 2}) /
      ∑ i, ![(3 : ℝ), 12] i ≤ 51 / 500 := by
  have hvar : ∀ i, ∫ x, x ^ 2 ∂ν i = ![(3 : ℝ), 12] i := by
    simp only [Fin.forall_fin_two]
    simp [ν, threePoint_sq]
    norm_num
  have hfourth : ∀ i, ∫ x, x ^ 4 ∂ν i = 3 * ![(3 : ℝ), 12] i ^ 2 := by
    simp only [Fin.forall_fin_two]
    simp [ν, threePoint_four]
    norm_num
  have h4 : ∀ i, Integrable (fun x : ℝ => x ^ 4) (ν i) := fun i => integrable_threePoint _ _
  have hmean : ∀ i, ∫ x, x ∂ν i = 0 := fun i => threePoint_mean _
  obtain ⟨hle, heq⟩ := heritabilityFraction_le h4 hmean hvar hfourth
    (R := 1) (fun i => one_apply_eq i) (T := 100) (by norm_num)
  have hMe : effectiveNumber (Measure.pi ν) 1 = 25 / 17 := by
    rw [(effectiveNumber_pi_one h4 hmean hvar hfourth).1]
    simp [Fin.sum_univ_two]
    norm_num
  refine hle.trans (le_of_eq ?_)
  rw [heq, hMe]
  simp [Fin.sum_univ_two]
  norm_num

end DomainsTest.Biology.StatisticalGenetics.EffectivePolygenicity
