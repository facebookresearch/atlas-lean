/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.RareVariantInference.GenomicControlSampleSize
public import DomainsTest.Biology.StatisticalGenetics.RareVariantInference.GenomicControl

@[expose] public section

open MeasureTheory MathlibExt.Biology.StatisticalGenetics.LDScore
  MathlibExt.Biology.StatisticalGenetics.LDScoreInflation
  MathlibExt.Biology.StatisticalGenetics.RareVariantInference.GenomicControl
  MathlibExtTest.Biology.StatisticalGenetics.RareVariantInference.GenomicControl
  Domains.Biology.StatisticalGenetics.GenomicControlSampleSize

namespace DomainsTest.Biology.StatisticalGenetics.GenomicControlSampleSize

/-! ### Two sample sizes with the same quantities per individual

On the eight-point space `μ8` of the genomic-control tests, with its mean-zero orthogonal sign
vectors `hrow`: `h² = 9/25` and one marker, with the effect `(3/5) * hrow 4` and the noise
`(4/5) * hrow i` of individual `i`, at `N = 2` and at `N = 4`. -/

/-- `N = 2` individuals, `M = 1` marker, `h² = 9/25`. -/
noncomputable def Dsmall : Model μ8 2 1 where
  h2 := 9 / 25
  beta := fun _ ω => 3 / 5 * hrow 4 ω
  eps := fun i ω => 4 / 5 * hrow ⟨i, by omega⟩ ω
  memLp_beta := fun _ => MemLp.of_discrete
  memLp_eps := fun _ => MemLp.of_discrete
  integral_beta_mul := by
    intro k l
    simp [Subsingleton.elim k l, integral_μ8, hrow]
    norm_num
  integral_eps_mul := by
    intro i i'
    fin_cases i <;> fin_cases i' <;> simp [integral_μ8, hrow] <;> norm_num
  integral_beta_mul_eps := by
    intro k i
    fin_cases i <;> simp [integral_μ8, hrow]

theorem Dsmall_hβ : ∀ k, ∫ ω, Dsmall.beta k ω ∂μ8 = 0 := fun _ => by
  norm_num [Dsmall, integral_μ8, hrow]

theorem Dsmall_hε : ∀ i, ∫ ω, Dsmall.eps i ω ∂μ8 = 0 := fun i => by
  fin_cases i <;> norm_num [Dsmall, integral_μ8, hrow]

/-- `N = 4` individuals, `M = 1` marker, `h² = 9/25`. -/
noncomputable def Dlarge : Model μ8 4 1 where
  h2 := 9 / 25
  beta := fun _ ω => 3 / 5 * hrow 4 ω
  eps := fun i ω => 4 / 5 * hrow ⟨i, by omega⟩ ω
  memLp_beta := fun _ => MemLp.of_discrete
  memLp_eps := fun _ => MemLp.of_discrete
  integral_beta_mul := by
    intro k l
    simp [Subsingleton.elim k l, integral_μ8, hrow]
    norm_num
  integral_eps_mul := by
    intro i i'
    fin_cases i <;> fin_cases i' <;> simp [integral_μ8, hrow] <;> norm_num
  integral_beta_mul_eps := by
    intro k i
    fin_cases i <;> simp [integral_μ8, hrow]

theorem Dlarge_hβ : ∀ k, ∫ ω, Dlarge.beta k ω ∂μ8 = 0 := fun _ => by
  norm_num [Dlarge, integral_μ8, hrow]

theorem Dlarge_hε : ∀ i, ∫ ω, Dlarge.eps i ω ∂μ8 = 0 := fun i => by
  fin_cases i <;> norm_num [Dlarge, integral_μ8, hrow]

/-- One standardized marker at `N = 2`. -/
def Xsmall : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]

/-- One standardized marker at `N = 4`. -/
def Xlarge : Matrix (Fin 4) (Fin 1) ℝ := !![1; -1; 1; -1]

theorem isStandardized_Xsmall : IsStandardized Xsmall := by
  intro k
  fin_cases k
  norm_num [Xsmall, Fin.sum_univ_two]

theorem isStandardized_Xlarge : IsStandardized Xlarge := by
  intro k
  fin_cases k
  norm_num [Xlarge, Fin.sum_univ_four]

theorem meanLDScore_Xsmall : meanLDScore Xsmall = 1 := by
  norm_num [meanLDScore, ldScore, ldCorr, Xsmall, Fin.sum_univ_two]

theorem meanLDScore_Xlarge : meanLDScore Xlarge = 1 := by
  norm_num [meanLDScore, ldScore, ldCorr, Xlarge, Fin.sum_univ_four]

/-- **Holds.** The two models share `h² = 9/25`, `ℓ̄ / M = 1` and the stratification term
`a = 1/4` (`s = 1`, with the axes `(1, 0)` and `(1, 0, 1, 0)`), so the excess of `λ_GC` over
`1 - h² = 16/25` doubles from `N = 2` to `N = 4`. -/
example : lambdaGC Dlarge Xlarge 1 ![1, 0, 1, 0] - (1 - 9 / 25) =
    (4 : ℕ) / (2 : ℕ) * (lambdaGC Dsmall Xsmall 1 ![1, 0] - (1 - 9 / 25)) :=
  (lambdaGC_sub_eq_div_mul_lambdaGC_sub Dsmall Xsmall two_ne_zero one_ne_zero
    isStandardized_Xsmall Dsmall_hβ Dsmall_hε (h2 := 9 / 25) rfl 1 ![1, 0] (a := 1 / 4)
    (fun j => by fin_cases j; norm_num [Xsmall, Fin.sum_univ_two])
    Dlarge Xlarge four_ne_zero one_ne_zero isStandardized_Xlarge Dlarge_hβ Dlarge_hε rfl 1
    ![1, 0, 1, 0] (fun j => by fin_cases j; norm_num [Xlarge, Fin.sum_univ_four])).1
    (by rw [meanLDScore_Xsmall, meanLDScore_Xlarge])

/-- The two factors computed from the definitions, independently of the theorem:
`λ_GC = 16/25 + 2 * (9/25 + 1/4) = 93/50` at `N = 2`. -/
example : lambdaGC Dsmall Xsmall 1 ![1, 0] = 93 / 50 := by
  simp [lambdaGC, integral_μ8, chiSqStrat, betaHatStrat, phenoStrat, Model.pheno, Dsmall, Xsmall,
    hrow, Fin.sum_univ_two]
  norm_num

/-- `λ_GC = 16/25 + 4 * (9/25 + 1/4) = 77/25` at `N = 4`; indeed
`77/25 - 16/25 = 2 * (93/50 - 16/25)`. -/
example : lambdaGC Dlarge Xlarge 1 ![1, 0, 1, 0] = 77 / 25 := by
  simp [lambdaGC, integral_μ8, chiSqStrat, betaHatStrat, phenoStrat, Model.pheno, Dlarge, Xlarge,
    hrow, Fin.sum_univ_four]
  norm_num

/-! ### No polygenic signal: no condition on `ℓ̄ / M` -/

/-- `N = 2` individuals, `M = 1` marker, `h² = 0`, unit-variance noise `hrow 0` and `hrow 1`. -/
noncomputable def Esmall : Model μ8 2 1 where
  h2 := 0
  beta := fun _ _ => 0
  eps := fun i => hrow ⟨i, by omega⟩
  memLp_beta := fun _ => MemLp.of_discrete
  memLp_eps := fun _ => MemLp.of_discrete
  integral_beta_mul := by intro k l; split_ifs <;> simp
  integral_eps_mul := by
    intro i i'
    fin_cases i <;> fin_cases i' <;> simp [integral_μ8, hrow] <;> norm_num
  integral_beta_mul_eps := by intro k i; simp

theorem Esmall_hβ : ∀ k, ∫ ω, Esmall.beta k ω ∂μ8 = 0 := fun _ => by simp [Esmall]

theorem Esmall_hε : ∀ i, ∫ ω, Esmall.eps i ω ∂μ8 = 0 := fun i => by
  fin_cases i <;> norm_num [Esmall, integral_μ8, hrow]

theorem meanLDScore_X0 : meanLDScore X0 = 1 := by
  norm_num [meanLDScore, ldScore, ldCorr, X0, Fin.sum_univ_two, Fin.sum_univ_four]

/-- The genomic-control test model `D0` (`N = 4`, two orthogonal markers) has `ℓ̄ / M = 1/2`,
and `Esmall` with its one marker has `ℓ̄ / M = 1`. -/
example : meanLDScore Xsmall / (1 : ℕ) ≠ meanLDScore X0 / (2 : ℕ) := by
  rw [meanLDScore_Xsmall, meanLDScore_X0]
  norm_num

/-- **Holds with `h² = 0`, whatever `ℓ̄ / M`.** `Esmall` (`N = 2`) and `D0` (`N = 4`) share `h² = 0`
and the stratification term `a = 1/16` (`s = 1`, with the axes `(1/2, 0)` and `(1, 0, 0, 0)`),
though not `ℓ̄ / M`; here `λ_GC = 1 + N / 16` is `9/8` at `N = 2` and
`5/4 = (4 / 2) * (9/8 - 1) + 1` at `N = 4`. -/
example : lambdaGC D0 X0 1 ![1, 0, 0, 0] =
    (4 : ℕ) / (2 : ℕ) * (lambdaGC Esmall Xsmall 1 ![1 / 2, 0] - 1) + 1 :=
  (lambdaGC_sub_eq_div_mul_lambdaGC_sub Esmall Xsmall two_ne_zero one_ne_zero
    isStandardized_Xsmall Esmall_hβ Esmall_hε (h2 := 0) rfl 1 ![1 / 2, 0] (a := 1 / 16)
    (fun j => by fin_cases j; norm_num [Xsmall, Fin.sum_univ_two])
    D0 X0 four_ne_zero two_ne_zero isStandardized_X0 D0_hβ D0_hε rfl 1 ![1, 0, 0, 0]
    (fun j => by fin_cases j <;> norm_num [X0, Fin.sum_univ_four])).2 rfl

/-! ### With polygenic signal the condition on `ℓ̄ / M` cannot be dropped -/

/-- `N = 2` individuals, `M = 2` markers, `h² = 8/9`: effects `(2/3) * hrow (k + 4)` and noise
`(1/3) * hrow i`, so `𝔼[β²] = 4/9 = h² / M` and `𝔼[ε²] = 1/9 = 1 - h²`. -/
noncomputable def Fsmall : Model μ8 2 2 where
  h2 := 8 / 9
  beta := fun k ω => 2 / 3 * hrow ⟨k + 4, by omega⟩ ω
  eps := fun i ω => 1 / 3 * hrow ⟨i, by omega⟩ ω
  memLp_beta := fun _ => MemLp.of_discrete
  memLp_eps := fun _ => MemLp.of_discrete
  integral_beta_mul := by
    intro k l
    fin_cases k <;> fin_cases l <;> simp [integral_μ8, hrow] <;> norm_num
  integral_eps_mul := by
    intro i i'
    fin_cases i <;> fin_cases i' <;> simp [integral_μ8, hrow] <;> norm_num
  integral_beta_mul_eps := by
    intro k i
    fin_cases k <;> fin_cases i <;> simp [integral_μ8, hrow]

theorem Fsmall_hβ : ∀ k, ∫ ω, Fsmall.beta k ω ∂μ8 = 0 := fun k => by
  fin_cases k <;> norm_num [Fsmall, integral_μ8, hrow]

theorem Fsmall_hε : ∀ i, ∫ ω, Fsmall.eps i ω ∂μ8 = 0 := fun i => by
  fin_cases i <;> norm_num [Fsmall, integral_μ8, hrow]

/-- `N = 4` individuals, `M = 2` markers, `h² = 8/9`: effects `(2/3) * hrow (k + 4)` and noise
`(1/3) * hrow i`. -/
noncomputable def Flarge : Model μ8 4 2 where
  h2 := 8 / 9
  beta := fun k ω => 2 / 3 * hrow ⟨k + 4, by omega⟩ ω
  eps := fun i ω => 1 / 3 * hrow ⟨i, by omega⟩ ω
  memLp_beta := fun _ => MemLp.of_discrete
  memLp_eps := fun _ => MemLp.of_discrete
  integral_beta_mul := by
    intro k l
    fin_cases k <;> fin_cases l <;> simp [integral_μ8, hrow] <;> norm_num
  integral_eps_mul := by
    intro i i'
    fin_cases i <;> fin_cases i' <;> simp [integral_μ8, hrow] <;> norm_num
  integral_beta_mul_eps := by
    intro k i
    fin_cases k <;> fin_cases i <;> simp [integral_μ8, hrow]

theorem Flarge_hβ : ∀ k, ∫ ω, Flarge.beta k ω ∂μ8 = 0 := fun k => by
  fin_cases k <;> norm_num [Flarge, integral_μ8, hrow]

theorem Flarge_hε : ∀ i, ∫ ω, Flarge.eps i ω ∂μ8 = 0 := fun i => by
  fin_cases i <;> norm_num [Flarge, integral_μ8, hrow]

/-- Two identical markers at `N = 2`: LD score `2` each, so `ℓ̄ / M = 1`. -/
def Xtwin : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, -1]

theorem isStandardized_Xtwin : IsStandardized Xtwin := by
  intro k
  fin_cases k <;> norm_num [Xtwin, Fin.sum_univ_two]

theorem meanLDScore_Xtwin : meanLDScore Xtwin = 2 := by
  norm_num [meanLDScore, ldScore, ldCorr, Xtwin, Fin.sum_univ_two]

/-- **Breaks.** `Fsmall` with `Xtwin` (`ℓ̄ / M = 1`) and `Flarge` with `X0` (`ℓ̄ / M = 1/2`) share
`h² = 8/9` and, without stratification, `a = 0`. Both have `λ_GC = 1/9 + 16/9 = 17/9`, so the
excess over `1 - h² = 1/9` does not double from `N = 2` to `N = 4`. -/
example : lambdaGC Flarge X0 0 0 - (1 - 8 / 9) ≠
    (4 : ℕ) / (2 : ℕ) * (lambdaGC Fsmall Xtwin 0 0 - (1 - 8 / 9)) := by
  rw [lambdaGC, lambdaGC, mean_integral_chiSqStrat_of_const Flarge X0 four_ne_zero two_ne_zero
      isStandardized_X0 Flarge_hβ Flarge_hε 0 0 (a := 0) (fun j => by simp),
    mean_integral_chiSqStrat_of_const Fsmall Xtwin two_ne_zero two_ne_zero isStandardized_Xtwin
      Fsmall_hβ Fsmall_hε 0 0 (a := 0) (fun j => by simp), meanLDScore_X0, meanLDScore_Xtwin]
  norm_num [Fsmall, Flarge]

/-! ### Calibrating a simulation to a biobank -/

/-- With no polygenic signal, an inflation `λ_GC = 12` at `N = 300,000` corresponds to
`λ_GC = (9,000 / 300,000) * (12 - 1) + 1 = 1.33` at `N = 9,000`, in any two models that share
the stratification term. -/
example {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁}
    {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {M₁ M₂ : ℕ} {a : ℝ}
    (D₁ : Model μ₁ 300000 M₁) (X₁ : Matrix (Fin 300000) (Fin M₁) ℝ) (hM₁ : M₁ ≠ 0)
    (hX₁ : IsStandardized X₁) (hβ₁ : ∀ k, ∫ ω, D₁.beta k ω ∂μ₁ = 0)
    (hε₁ : ∀ i, ∫ ω, D₁.eps i ω ∂μ₁ = 0) (hh₁ : D₁.h2 = 0) (s₁ : ℝ) (c₁ : Fin 300000 → ℝ)
    (ha₁ : ∀ j, s₁ ^ 2 * ((∑ i, X₁ i j * c₁ i) / (300000 : ℕ)) ^ 2 = a)
    (D₂ : Model μ₂ 9000 M₂) (X₂ : Matrix (Fin 9000) (Fin M₂) ℝ) (hM₂ : M₂ ≠ 0)
    (hX₂ : IsStandardized X₂) (hβ₂ : ∀ k, ∫ ω, D₂.beta k ω ∂μ₂ = 0)
    (hε₂ : ∀ i, ∫ ω, D₂.eps i ω ∂μ₂ = 0) (hh₂ : D₂.h2 = 0) (s₂ : ℝ) (c₂ : Fin 9000 → ℝ)
    (ha₂ : ∀ j, s₂ ^ 2 * ((∑ i, X₂ i j * c₂ i) / (9000 : ℕ)) ^ 2 = a)
    (hlam : lambdaGC D₁ X₁ s₁ c₁ = 12) : lambdaGC D₂ X₂ s₂ c₂ = 133 / 100 := by
  rw [(lambdaGC_sub_eq_div_mul_lambdaGC_sub D₁ X₁ (by norm_num) hM₁ hX₁ hβ₁ hε₁ hh₁ s₁ c₁ ha₁
    D₂ X₂ (by norm_num) hM₂ hX₂ hβ₂ hε₂ hh₂ s₂ c₂ ha₂).2 rfl, hlam]
  norm_num

#print axioms lambdaGC_sub_eq_div_mul_lambdaGC_sub

end DomainsTest.Biology.StatisticalGenetics.GenomicControlSampleSize
