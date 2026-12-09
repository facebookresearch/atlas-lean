/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.ClassicalMechanics.WaveEquation.FringeVisibility
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Tests for fringe visibility

A probability measure on two equally weighted outcomes tests coherent beams with unequal and
equal intensities, partially coherent fluctuating beams, and positive-intensity beams with zero
mutual coherence. The centred covariance criterion is also exercised with nonzero means.

Sources: F. Zernike, *The concept of degree of coherence and its application to optical problems*,
Physica 5 (1938), 785–795; R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on
Physics*, Volume I, New Millennium Edition, Sections 32-4 and 29-5.
-/

open MeasureTheory Complex

namespace MathlibExtTest.Physics.FringeVisibility

private noncomputable def P : Measure Bool :=
  (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure P := ⟨by
  simp only [P, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

@[simp] private theorem real_univ : P.real {false, true} = 1 := by
  have heq : ({false, true} : Set Bool) = Set.univ := by
    ext b
    cases b <;> simp
  rw [heq]
  change (P Set.univ).toReal = 1
  rw [measure_univ]
  rfl

private theorem pair_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : Bool → F) :
    (∫ b, f b ∂P) = (2 : ℝ)⁻¹ • (f true + f false) := by
  rw [P, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp))]
  simp

private theorem pair_memLp (f : Bool → ℂ) : MemLp f 2 P := by
  apply MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
    (max ‖f true‖ ‖f false‖)
  filter_upwards [] with b
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

private noncomputable def visibility (E₁ E₂ : Bool → ℂ) : ℝ :=
  let J : ℝ → ℝ := fun φ => ∫ b, ‖E₁ b + exp (↑φ * I) * E₂ b‖ ^ 2 ∂P
  ((⨆ φ, J φ) - ⨅ φ, J φ) / ((⨆ φ, J φ) + ⨅ φ, J φ)

private noncomputable def fluctuating (b : Bool) : ℂ := if b then 1 else 3

private noncomputable def centred (b : Bool) : ℂ := if b then 1 else -1

private theorem unequal_coherent :
    let J : ℝ → ℝ := fun φ => ∫ _ : Bool, ‖(2 : ℂ) + exp (↑φ * I)‖ ^ 2 ∂P
    IsGreatest (Set.range J) 9 ∧ IsLeast (Set.range J) 1 ∧
      visibility (fun _ => 2) (fun _ => 1) = 4 / 5 ∧
      visibility (fun _ => 2) (fun _ => 1) < 1 := by
  have h := MathlibExt.Physics.fringe_visibility P (fun _ => 2) (fun _ => 1)
    (pair_memLp _) (pair_memLp _) (by norm_num [pair_integral])
    (by norm_num [pair_integral])
  have hmax := h.2.2.1.1
  have hmin := h.2.2.1.2.1
  have hV := h.2.2.1.2.2
  have hlt := h.2.2.2.2.2.2.2
  change visibility (fun _ => 2) (fun _ => 1) = _ at hV
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [pair_integral, hs4] at hmax hmin hV hlt
  refine ⟨?_, ?_, hV, ?_⟩
  · simpa [pair_integral] using hmax
  · simpa [pair_integral] using hmin
  · simpa [visibility, pair_integral] using hlt

private theorem balanced_coherent :
    let J : ℝ → ℝ := fun φ => ∫ _ : Bool, ‖(1 : ℂ) + exp (↑φ * I)‖ ^ 2 ∂P
    visibility (fun _ => 1) (fun _ => 1) = 1 ∧
      IsGreatest (Set.range J) 4 ∧ IsLeast (Set.range J) 0 := by
  have h := MathlibExt.Physics.fringe_visibility P (fun _ => 1) (fun _ => 1)
    (pair_memLp _) (pair_memLp _) (by norm_num [pair_integral])
    (by norm_num [pair_integral])
  have hV := h.2.2.1.2.2
  have hmax := h.2.2.1.1
  have hmin := h.2.2.1.2.1
  change visibility (fun _ => 1) (fun _ => 1) = _ at hV
  norm_num [pair_integral] at hV hmax hmin
  refine ⟨hV, ?_, ?_⟩
  · simpa [pair_integral] using hmax
  · simpa [pair_integral] using hmin

private theorem partially_coherent :
    visibility (fun _ => 1) fluctuating = 2 / 3 ∧
      visibility (fun _ => 1) fluctuating < ‖(2 : ℂ) / ↑(Real.sqrt 5)‖ ∧
      visibility (fun _ => 1) fluctuating < 2 * Real.sqrt 5 / 6 ∧
      ‖(2 : ℂ) / ↑(Real.sqrt 5)‖ < 1 ∧
      ¬∃ c : ℂ, fluctuating =ᵐ[P] fun _ => c := by
  have h := MathlibExt.Physics.fringe_visibility P (fun _ => 1) fluctuating
    (pair_memLp _) (pair_memLp _) (by norm_num [pair_integral])
    (by norm_num [pair_integral, fluctuating])
  have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnorm : ‖(2 : ℂ) / ↑(Real.sqrt 5)‖ = 2 / Real.sqrt 5 := by
    simp [norm_real, Real.norm_of_nonneg hs.le]
  have hV := h.2.2.1.2.2
  change visibility (fun _ => 1) fluctuating = _ at hV
  norm_num [pair_integral, fluctuating, hnorm, map_ofNat, abs_of_pos hs] at hV
  have hvalue : visibility (fun _ => 1) fluctuating = 2 / 3 := by
    rw [hV]
    field_simp
    ring
  have hcoh : ‖(2 : ℂ) / ↑(Real.sqrt 5)‖ < 1 := by
    rw [hnorm, div_lt_one hs]
    nlinarith
  refine ⟨hvalue, ?_, ?_, hcoh, ?_⟩
  · rw [hvalue, hnorm, lt_div_iff₀ hs]
    nlinarith
  · rw [hvalue]
    nlinarith
  · intro hc
    have he := h.2.1.2.1.mpr (by simpa using hc)
    norm_num [pair_integral, fluctuating, map_ofNat, abs_of_pos hs] at he
    rw [hnorm] at hcoh
    linarith

private theorem zero_coherence :
    (∀ φ : ℝ, (∫ b : Bool, ‖(2 : ℂ) + exp (↑φ * I) * centred b‖ ^ 2 ∂P) = 5) ∧
      visibility (fun _ => 2) centred = 0 ∧
      (∫ b, (2 : ℂ) * (starRingEnd ℂ) (centred b) ∂P) = 0 ∧
      (∫ b, centred b ∂P) = 0 := by
  have h := MathlibExt.Physics.fringe_visibility P (fun _ => 2) centred
    (pair_memLp _) (pair_memLp _) (by norm_num [pair_integral])
    (by norm_num [pair_integral, centred])
  have hz : (∫ b, (2 : ℂ) * (starRingEnd ℂ) (centred b) ∂P) /
      ↑(Real.sqrt ((∫ _ : Bool, ‖(2 : ℂ)‖ ^ 2 ∂P) *
        (∫ b, ‖centred b‖ ^ 2 ∂P))) = 0 := by
    norm_num [pair_integral, centred]
  have hc := h.2.1.2.2.2.1 hz
  have hV := h.2.2.1.2.2
  have hcov := h.2.1.2.2.2.2 (by norm_num [pair_integral, centred])
  change visibility (fun _ => 2) centred = _ at hV
  have hm := (hcov.mp hz).resolve_left (by norm_num [pair_integral])
  refine ⟨?_, ?_, ?_, hm⟩
  · intro φ
    have hφ := hc φ
    norm_num [pair_integral, centred] at hφ
    simpa [pair_integral, centred] using hφ
  · simpa [pair_integral, centred] using hV
  · exact h.2.1.2.2.1.mp hz

private theorem nonzero_means_zero_covariance :
    (∫ _ : Bool, (2 : ℂ) * (starRingEnd ℂ) (1 : ℂ) ∂P) /
      ↑(Real.sqrt ((∫ _ : Bool, ‖(2 : ℂ)‖ ^ 2 ∂P) *
        (∫ _ : Bool, ‖(1 : ℂ)‖ ^ 2 ∂P))) ≠ 0 := by
  have h := MathlibExt.Physics.fringe_visibility P (fun _ => 2) (fun _ => 1)
    (pair_memLp _) (pair_memLp _) (by norm_num [pair_integral])
    (by norm_num [pair_integral])
  have hcov := h.2.1.2.2.2.2 (by norm_num [pair_integral])
  exact hcov.not.mpr (by norm_num [pair_integral])

private theorem zero_mean_left :
    ∀ φ : ℝ, (∫ b : Bool, ‖centred b + exp (↑φ * I) * (2 : ℂ)‖ ^ 2 ∂P) = 5 := by
  have h := MathlibExt.Physics.fringe_visibility P centred (fun _ => 2)
    (pair_memLp _) (pair_memLp _) (by norm_num [pair_integral, centred])
    (by norm_num [pair_integral])
  have hcov := h.2.1.2.2.2.2 (by norm_num [pair_integral, centred])
  have hz := hcov.mpr (Or.inl (by norm_num [pair_integral, centred]))
  intro φ
  have hφ := h.2.1.2.2.2.1 hz φ
  norm_num [pair_integral, centred] at hφ
  simpa [pair_integral, centred] using hφ

private theorem phase_shifted (φ : ℝ) :
    (∫ _ : Bool, ‖(1 : ℂ) + exp (↑φ * I) * I‖ ^ 2 ∂P) = 2 - 2 * Real.sin φ := by
  have h := MathlibExt.Physics.fringe_visibility P (fun _ => 1) (fun _ => I)
    (pair_memLp _) (pair_memLp _) (by norm_num [pair_integral])
    (by norm_num [pair_integral])
  have hfirst : (∫ _ : Bool, ‖(1 : ℂ) + exp (↑φ * I) * I‖ ^ 2 ∂P) =
      1 + 1 + 2 * (exp (-(↑φ * I)) * -I).re := by
    simpa [pair_integral] using (h.1 φ).1
  rw [hfirst]
  simp [Complex.mul_re, Complex.exp_im, Complex.mul_im]
  ring

end MathlibExtTest.Physics.FringeVisibility
