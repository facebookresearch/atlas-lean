/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ConfoundedGLM
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for the confounded exponential-family GLM

Two genes, one covariate and one confounder: with direct effect `B = (1, 0)ᵀ`, dense loading
`Γ = (1, 1)ᵀ` and projection coefficient `D = 2`, regression on the covariate alone gives the
confounded coefficient `B + Γ D = (3, 2)ᵀ`. The projection onto the column space of `Γ` is the
`2 × 2` matrix with all entries `1/2`; projecting it out removes `Γ D` exactly. The part of `B`
that the projection loses is `P_Γ B = (1/2, 1/2)ᵀ ≠ 0`, so at fixed `p` the direct effect is not
identified; it meets the entry bound `(M / τ) ‖B_ℓ‖₁` behind Proposition 1 with equality
(`τ = 2`, `M = 1`).

Under a probability measure, the second-moment matrix `E[u vᵀ]` of constant vectors is `u vᵀ`; for a
fair two-point variable `x = 2` or `0` it is the uncentred moment `E[x²] = 2`, not the variance `1`;
and an entry whose integrand is not integrable is `0` (Bochner convention), as for the constant `1`
under Lebesgue measure.
-/

@[expose] public section

open Matrix MathlibExt.Probability.Statistics.LinearModel

namespace DomainsTest.Biology.Omics.ConfoundedGLM

open Domains.Biology.Omics.ConfoundedGLM

/-! ### Regression bias and its removal -/

/-- Direct effect of the covariate on two genes: only gene `0` responds. -/
def B₂ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- Dense loading of the confounder. -/
def Γ₂ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]

/-- Projection coefficient of the confounder on the covariate. -/
def D₂ : Matrix (Fin 1) (Fin 1) ℝ := !![2]

/-- The projection coefficient `E[z x] E[x²]⁻¹` with `E[z x] = 2` and `E[x²] = 1`. -/
example : projCoef !![2] !![1] = D₂ := by
  simp [projCoef, D₂]

/-- Regression on the covariate alone gives `B + Γ D = (3, 2)ᵀ`, not `B`. -/
theorem confounded_coefficient : B₂ + Γ₂ * D₂ = !![3; 2] ∧ B₂ + Γ₂ * D₂ ≠ B₂ := by
  have h : B₂ + Γ₂ * D₂ = !![3; 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B₂, Γ₂, D₂]
  refine ⟨h, fun h' => ?_⟩
  have := congrFun (congrFun (h.symm.trans h') 0) 0
  simp [B₂] at this

/-- `x = 1`, `z = 2`: the latent component `w = z - D x` vanishes and `θ = (3, 2)`. -/
example : naturalParam B₂ Γ₂ ![1] ![2] = ![3, 2] ∧ latentResidual D₂ ![1] ![2] = 0 := by
  constructor
  · ext i
    fin_cases i <;> norm_num [naturalParam, B₂, Γ₂]
  · ext i
    fin_cases i
    simp [latentResidual, D₂]

theorem det_Γ₂ : IsUnit (Γ₂ᵀ * Γ₂) := by
  rw [isUnit_iff_isUnit_det]
  have : (Γ₂ᵀ * Γ₂).det = 2 := by
    simp [Γ₂, Matrix.det_unique, Matrix.mul_apply]
    norm_num
  rw [this]
  exact isUnit_iff_ne_zero.mpr two_ne_zero

theorem hatMatrix_Γ₂ : hatMatrix Γ₂ = !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := by
  have hinv : (Γ₂ᵀ * Γ₂)⁻¹ = !![1 / 2] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i
    fin_cases j
    simp [Γ₂, Matrix.mul_apply]
    norm_num
  rw [hatMatrix, olsMatrix_eq, ← Matrix.mul_assoc, hinv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Γ₂, Matrix.mul_apply]

theorem residualMatrix_Γ₂ : residualMatrix Γ₂ = !![1 / 2, -1 / 2; -1 / 2, 1 / 2] := by
  rw [residualMatrix, ← hatMatrix, hatMatrix_Γ₂]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- Projecting out the column space of `Γ` removes the confounding term exactly. -/
theorem orthProj_confounded :
    residualMatrix Γ₂ * (B₂ + Γ₂ * D₂) = residualMatrix Γ₂ * B₂ ∧
      residualMatrix Γ₂ * B₂ = !![1 / 2; -1 / 2] := by
  rw [residualMatrix_Γ₂]
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B₂, Γ₂, D₂, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num

/-- The same at the level of natural parameters: `P_Γ^⊥ θ = P_Γ^⊥ B x`. -/
example (x : Fin 1 → ℝ) (z : Fin 1 → ℝ) :
    residualMatrix Γ₂ *ᵥ naturalParam B₂ Γ₂ x z = residualMatrix Γ₂ *ᵥ (B₂ *ᵥ x) :=
  orthProj_naturalParam det_Γ₂ B₂ x z

/-- At fixed `p` the direct effect is not identified: `P_Γ B = (1/2, 1/2)ᵀ ≠ 0`. -/
theorem hatMatrix_mul_B₂ : hatMatrix Γ₂ * B₂ = !![1 / 2; 1 / 2] := by
  rw [hatMatrix_Γ₂]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B₂, Matrix.mul_apply, Fin.sum_univ_two]

theorem spiked_Γ₂ : Γ₂ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Γ₂ᵀ = of fun _ _ => 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Γ₂, Matrix.mul_apply]

theorem two_le_sortedEigenvalue :
    (2 : ℝ) ≤ sortedEigenvalue (Γ₂ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Γ₂ᵀ)
      (Fintype.card (Fin 1)) := by
  have hS : (Γ₂ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Γ₂ᵀ).IsHermitian := by
    have h := isHermitian_mul_mul_conjTranspose Γ₂ (isHermitian_one (n := Fin 1) (α := ℝ))
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  rw [Fintype.card_fin]
  refine le_sortedEigenvalue_one_of_mulVec_eq_smul hS (v := fun _ => 1)
    (fun h => by simpa using congrFun h 0) ?_
  rw [spiked_Γ₂]
  ext i
  simp [mulVec, dotProduct]

/-- The bound `|(P_Γ B)_{jℓ}| ≤ (M / τ) ‖B_ℓ‖₁` of Proposition 1 with `τ = 2`, `M = 1`. -/
theorem bound_B₂ (j : Fin 2) :
    |(hatMatrix Γ₂ * B₂) j 0| ≤ 1 / 2 * ∑ l, |B₂ l 0| :=
  abs_hatMatrix_mul_apply_le (isHermitian_one (n := Fin 1) (α := ℝ))
    (by norm_num : (0 : ℝ) < 2) two_le_sortedEigenvalue
    (fun j => by rw [spiked_Γ₂]; simp) B₂ j 0

/-- The bound is attained: both sides are `1/2`. -/
example (j : Fin 2) : |(hatMatrix Γ₂ * B₂) j 0| = 1 / 2 * ∑ l, |B₂ l 0| := by
  rw [hatMatrix_mul_B₂]
  fin_cases j <;> simp [B₂, Fin.sum_univ_two]

/-! ### Second-moment matrices -/

section SecondMoment

open MeasureTheory
open scoped ENNReal

/-- Under a probability measure, the constant vectors `u = (1, 2)` and `v = (3)` have
`E[u vᵀ] = u vᵀ = (3, 6)ᵀ`. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    secondMoment μ (fun _ => ![(1 : ℝ), 2]) (fun _ => ![3]) = !![3; 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [secondMoment]

/-- The fair law on `Bool`. -/
noncomputable def fairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

theorem integral_fairCoin (f : Bool → ℝ) : ∫ b, f b ∂fairCoin = (f true + f false) / 2 := by
  rw [fairCoin, integral_smul_measure,
    integral_add_measure Integrable.of_finite Integrable.of_finite, integral_dirac, integral_dirac,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- A two-point variable `x`, equal to `2` or `0` with probability `1/2` each: its second-moment
matrix is the uncentred moment `E[x²] = 2`, while its variance is `1`. -/
example :
    secondMoment fairCoin (fun b => ![if b then (2 : ℝ) else 0])
      (fun b => ![if b then (2 : ℝ) else 0]) = !![2] := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [secondMoment, of_apply]
  rw [integral_fairCoin]
  norm_num

/-- The Bochner convention: an entry whose integrand is not integrable is `0`. Under Lebesgue
measure on `ℝ` the constant `1` is not integrable, so its second-moment matrix is `0`. -/
example : secondMoment (volume : Measure ℝ) (fun _ => ![(1 : ℝ)]) (fun _ => ![1]) = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [secondMoment, measureReal_def]

end SecondMoment

end DomainsTest.Biology.Omics.ConfoundedGLM
