/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TemporalProgressionDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Tests for the temporal progression distance: a two-sample cohort (a non-vacuity witness for
`TumorCohort` and its hypotheses) worked out exactly through every step of the construction,
from the nearest-neighbour scale to `Q`, its spectral form and the TPD. -/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.TemporalProgressionDistance

open Domains.Biology.CancerGenomics.TemporalProgressionDistance TumorCohort Matrix Finset

/-- Two samples with one gene: profiles `0` and `1`, stages `1` and `2`, neighbour rank `κ = 1`.
-/
noncomputable def twoSamples : TumorCohort (Fin 2) 1 where
  profile := ![0, EuclideanSpace.single 0 1]
  stage := ![1, 2]
  neighbourRank := 1

theorem dist_profile : dist (twoSamples.profile 0) (twoSamples.profile 1) = 1 := by
  simp [twoSamples]

theorem erase_zero : (univ : Finset (Fin 2)).erase 0 = {1} := by decide

theorem erase_one : (univ : Finset (Fin 2)).erase 1 = {0} := by decide

/-- Both local scales are `1`: each sample's nearest neighbour is the other one, at distance `1`.
-/
theorem localScale_eq (x : Fin 2) : twoSamples.localScale x = 1 := by
  fin_cases x
  · simp [localScale, knnDistance, erase_zero, twoSamples]
  · simp [localScale, knnDistance, erase_one, twoSamples]

/-- Boundary ranks: `κ ≥ N` gives `0`, and `κ = 0` gives the nearest-neighbour distance. -/
example : knnDistance twoSamples.profile 2 0 = 0 := by
  simp [knnDistance, erase_zero]

example : knnDistance twoSamples.profile 0 0 = 1 := by
  simp [knnDistance, erase_zero, twoSamples]

/-- The hypotheses of `localScale_pos` hold: the profiles are distinct and `1 ≤ κ ≤ N - 1`. -/
example (x : Fin 2) : 0 < twoSamples.localScale x := by
  refine twoSamples.localScale_pos ?_ (by simp [twoSamples]) (by simp [twoSamples]) x
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd (congrArg (· 0) hab) (by simp [twoSamples])
  · exact absurd (congrArg (· 0) hab) (by simp [twoSamples])
  · rfl

/-- `ω = 1 + |1 - 2| = 2` and `γ = 2 / (1 + 1) = 1` across the two samples. -/
theorem bandwidth_zero_one : twoSamples.bandwidth 0 1 = 1 := by
  simp only [bandwidth, stageWeight, localScale_eq]
  norm_num [twoSamples]

theorem similarity_eq : twoSamples.similarity =
    !![1, Real.exp (-1); Real.exp (-1), 1] := by
  have h01 : twoSamples.similarity 0 1 = Real.exp (-1) := by
    rw [similarity_apply, bandwidth_zero_one, ← dist_eq_norm, dist_profile]
    norm_num
  ext x y
  fin_cases x <;> fin_cases y
  · simp [similarity_self]
  · simpa using h01
  · simpa [twoSamples.isSymm_similarity.apply 0 1] using h01
  · simp [similarity_self]

/-- `D(x) = 1 + e⁻¹` for both samples. -/
theorem density_eq (x : Fin 2) : twoSamples.density x = 1 + Real.exp (-1) := by
  fin_cases x
  · simp [density, similarity_eq, Fin.sum_univ_two]
  · simp [density, similarity_eq, Fin.sum_univ_two]
    ring

/-- `E(x) = (1 + e⁻¹) / (1 + e⁻¹)² = 1 / (1 + e⁻¹)` for both samples. -/
theorem rowNormalization_eq (x : Fin 2) :
    twoSamples.rowNormalization x = 1 / (1 + Real.exp (-1)) := by
  have hD : 1 + Real.exp (-1) ≠ 0 := by positivity
  simp only [rowNormalization, anisotropicKernel_apply, density_eq, ← sum_div]
  rw [show ∑ y, twoSamples.similarity x y = 1 + Real.exp (-1) from density_eq x]
  field_simp

private theorem inv_sqrt_mul_mul_inv_sqrt {t : ℝ} (ht : 0 < t) (h : ℝ) :
    (√t)⁻¹ * h * (√t)⁻¹ = h / t := by
  rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt ht.le, div_eq_inv_mul]

/-- `P = S / (1 + e⁻¹)`: `P_{xx} = 1 / (1 + e⁻¹)` and `P_{01} = e⁻¹ / (1 + e⁻¹)`. -/
theorem transitionMatrix_eq : twoSamples.transitionMatrix =
    !![1 / (1 + Real.exp (-1)), Real.exp (-1) / (1 + Real.exp (-1));
      Real.exp (-1) / (1 + Real.exp (-1)), 1 / (1 + Real.exp (-1))] := by
  have hD : 0 < 1 + Real.exp (-1) := by positivity
  have hE : 0 < 1 / (1 + Real.exp (-1)) := by positivity
  ext x y
  rw [transitionMatrix_apply, rowNormalization_eq, rowNormalization_eq,
    inv_sqrt_mul_mul_inv_sqrt hE, anisotropicKernel_apply, density_eq, density_eq]
  fin_cases x <;> fin_cases y <;>
  · simp [similarity_eq]
    field_simp

/-- `ψ₀ = (1/√2, 1/√2)`. -/
theorem stationaryVector_eq (x : Fin 2) : twoSamples.stationaryVector x = (√2)⁻¹ := by
  have hE : 0 < 1 / (1 + Real.exp (-1)) := by positivity
  rw [stationaryVector_apply, Fin.sum_univ_two, rowNormalization_eq, rowNormalization_eq,
    rowNormalization_eq, ← two_mul, Real.sqrt_mul zero_le_two, div_mul_cancel_right₀
      (Real.sqrt_pos.2 hE).ne']

/-- `P̃ = P - ψ₀ ψ₀ᵀ = (l₁ / 2) [[1, -1], [-1, 1]]` with `l₁ = (1 - e⁻¹) / (1 + e⁻¹)`. -/
theorem deflatedTransitionMatrix_eq : twoSamples.deflatedTransitionMatrix =
    !![(1 - Real.exp (-1)) / (2 * (1 + Real.exp (-1))),
      -((1 - Real.exp (-1)) / (2 * (1 + Real.exp (-1))));
      -((1 - Real.exp (-1)) / (2 * (1 + Real.exp (-1)))),
      (1 - Real.exp (-1)) / (2 * (1 + Real.exp (-1)))] := by
  have hD : 0 < 1 + Real.exp (-1) := by positivity
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]
  ext x y
  rw [deflatedTransitionMatrix, deflation_apply, stationaryVector_eq, stationaryVector_eq, h2,
    transitionMatrix_eq]
  fin_cases x <;> fin_cases y <;>
  · simp
    field_simp
    ring

/-- **`Q` in closed form.** `Q = ((e - 1) / 4) [[1, -1], [-1, 1]]`. -/
theorem accumulatedTransitions_eq_explicit : twoSamples.accumulatedTransitions =
    !![(Real.exp 1 - 1) / 4, -((Real.exp 1 - 1) / 4);
      -((Real.exp 1 - 1) / 4), (Real.exp 1 - 1) / 4] := by
  have he : 0 < Real.exp (-1) := Real.exp_pos _
  have hD : 0 < 1 + Real.exp (-1) := by positivity
  have hE1 : Real.exp 1 = (Real.exp (-1))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [accumulatedTransitions_eq, sub_eq_iff_eq_add]
  apply inv_eq_right_inv
  rw [deflatedTransitionMatrix_eq, hE1]
  ext x y
  fin_cases x <;> fin_cases y <;>
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    ring

/-- **The spectral form of `Q`.** `ψ₁ = (1/√2, -1/√2)` is an eigenvector of `P` for
`l₁ = (e - 1) / (e + 1) ∈ (-1, 1)`, and `Q = (l₁ / (1 - l₁)) ψ₁ ψ₁ᵀ`. -/
theorem spectral_form :
    let ψ₁ : Fin 2 → ℝ := ![(√2)⁻¹, -(√2)⁻¹]
    let l₁ : ℝ := (Real.exp 1 - 1) / (Real.exp 1 + 1)
    twoSamples.transitionMatrix *ᵥ ψ₁ = l₁ • ψ₁ ∧ |l₁| < 1 ∧
      twoSamples.accumulatedTransitions = (l₁ / (1 - l₁)) • vecMulVec ψ₁ ψ₁ := by
  intro ψ₁ l₁
  have hE : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have hE1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]
  refine ⟨?_, ?_, ?_⟩
  · rw [transitionMatrix_eq, hE1]
    ext x
    fin_cases x <;>
    · simp [ψ₁, l₁, mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      ring
  · rw [abs_lt]
    constructor
    · rw [lt_div_iff₀ (by linarith)]
      linarith
    · rw [div_lt_one (by linarith)]
      linarith
  · have hv : vecMulVec ψ₁ ψ₁ = !![1 / 2, -(1 / 2); -(1 / 2), 1 / 2] := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [ψ₁, vecMulVec_apply, h2]
    have hc : l₁ / (1 - l₁) = (Real.exp 1 - 1) / 2 := by
      have h1 : Real.exp 1 + 1 ≠ 0 := by positivity
      simp only [l₁]
      field_simp
      ring
    rw [accumulatedTransitions_eq_explicit, hv, hc]
    ext x y
    fin_cases x <;> fin_cases y <;> simp <;> ring

/-- **The exact TPD.** `TPD(x₀, x₁) = (e - 1) / √2`. -/
theorem tpd_zero_one : twoSamples.tpd 0 1 = (Real.exp 1 - 1) / √2 := by
  have hE : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  rw [tpd, accumulatedTransitions_eq_explicit]
  simp only [Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos (by linarith) h2), div_mul_div_comm,
    Real.mul_self_sqrt zero_le_two]
  ring

/-- TPD is a genuine pseudometric here: distinct samples are at positive distance. -/
example : 0 < twoSamples.tpd 0 1 := by
  have hE : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  rw [tpd_zero_one]
  exact div_pos (by linarith) (Real.sqrt_pos.2 two_pos)

example : twoSamples.tpd 1 0 = (Real.exp 1 - 1) / √2 := by
  rw [tpd_comm, tpd_zero_one]

/-- The root: relative to the stage-2 reference sample `x₁`, the only stage-1 sample `x₀` is
the root, and the progression score of `x₁` is `(e - 1) / √2`. -/
example : twoSamples.IsProgressionRoot 1 0 := by
  refine ⟨fun y => ?_, fun y => ?_, fun x hx => ?_⟩
  · fin_cases y <;> simp [twoSamples]
  · fin_cases y <;> simp [twoSamples]
  · fin_cases x
    · exact le_rfl
    · exact absurd (hx 0) (by simp [twoSamples])

example : twoSamples.progressionScore 0 1 = (Real.exp 1 - 1) / √2 :=
  tpd_zero_one

example : ∃ x₀, twoSamples.IsProgressionRoot 1 x₀ :=
  twoSamples.exists_isProgressionRoot 1 fun y => by fin_cases y <;> simp [twoSamples]

end DomainsTest.Biology.CancerGenomics.TemporalProgressionDistance
