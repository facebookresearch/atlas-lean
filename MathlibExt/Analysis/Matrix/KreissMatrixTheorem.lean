/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The elementary direction of the Kreiss matrix theorem

A uniform bound on all nonnegative powers of a matrix bounds its resolvent outside the unit
circle, in the operator norm induced by the Euclidean norm. The geometric-series argument
works in any complex Banach algebra. As a consequence, the ε-pseudospectrum lies in the
closed disc of radius `1 + C * ε`, with spectral points included by definition.

See L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial
Differential Equations*, §4.5, equations (4.5.6)–(4.5.9).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace MathlibExt.Kreiss

/-- The closed ε-pseudospectrum. At a spectral point the resolvent norm is interpreted as
infinite, not as the norm of the totalized inverse used by `resolvent`.
The intended parameter range is `0 < ε`. -/
noncomputable def pseudospectrum {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (A : R) (ε : ℝ) : Set ℂ :=
  {z | z ∈ spectrum ℂ A ∨ 1 / ε ≤ ‖resolvent A z‖}

/-- A bound on every power gives genuine invertibility outside the unit disc and the
resolvent estimate there. Apply the geometric series to `z⁻¹ • A`: its powers are bounded
by `C * ‖z‖⁻¹ ^ n`, even when `‖A‖` itself exceeds `‖z‖`. -/
theorem resolvent_le_of_power_bounded {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {A : R} {C : ℝ} (hC : ∀ n : ℕ, ‖A ^ n‖ ≤ C)
    {z : ℂ} (hz : 1 < ‖z‖) :
    z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ C / (‖z‖ - 1) := by
  have hp : 0 < ‖z‖ := lt_trans zero_lt_one hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hp
  let B : R := z⁻¹ • A
  have hq : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
  have hgeom := hasSum_geometric_of_lt_one (inv_nonneg.mpr hp.le) hq
  have hmajor (n : ℕ) : ‖B ^ n‖ ≤ C * ‖z‖⁻¹ ^ n := by
    change ‖(z⁻¹ • A) ^ n‖ ≤ _
    rw [smul_pow, norm_smul, norm_pow, norm_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (inv_nonneg.mpr hp.le) n)
  have hs : Summable (fun n : ℕ => B ^ n) := (hgeom.mul_left C).summable.of_norm_bounded hmajor
  let S : R := ∑' n : ℕ, B ^ n
  have hS : ‖S‖ ≤ C * (1 - ‖z‖⁻¹)⁻¹ := tsum_of_norm_bounded (hgeom.mul_left C) hmajor
  have hshift : algebraMap ℂ R z - A = z • (1 - B) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub]
    change z • (1 : R) - A = z • (1 : R) - z • (z⁻¹ • A)
    rw [smul_smul, mul_inv_cancel₀ hz0, one_smul]
  let U : Rˣ :=
    ⟨algebraMap ℂ R z - A, z⁻¹ • S,
      by rw [hshift, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hz0,
              one_smul, hs.one_sub_mul_tsum_pow],
      by rw [hshift, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hz0,
              one_smul, hs.tsum_pow_mul_one_sub]⟩
  refine ⟨spectrum.mem_resolventSet_iff.mpr ⟨U, rfl⟩, ?_⟩
  have hR : resolvent A z = z⁻¹ • S := by
    change Ring.inverse (U : R) = (↑U⁻¹ : R)
    exact Ring.inverse_unit U
  rw [hR, norm_smul, norm_inv]
  calc
    ‖z‖⁻¹ * ‖S‖ ≤ ‖z‖⁻¹ * (C * (1 - ‖z‖⁻¹)⁻¹) :=
      mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hp.le)
    _ = C / (‖z‖ - 1) := by
      field_simp [hp.ne', (sub_pos.mpr hz).ne']

/-- The pseudospectral form of the power-bound implication, including spectral points. -/
theorem norm_le_of_mem_pseudospectrum {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {A : R} {C ε : ℝ} (hC : ∀ n : ℕ, ‖A ^ n‖ ≤ C)
    (hε : 0 < ε) {z : ℂ} (hz : z ∈ pseudospectrum A ε) : ‖z‖ ≤ 1 + C * ε := by
  have hC₀ : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  by_cases h : 1 < ‖z‖
  · obtain ⟨hinv, hbound⟩ := resolvent_le_of_power_bounded hC h
    change z ∈ spectrum ℂ A ∨ 1 / ε ≤ ‖resolvent A z‖ at hz
    rcases hz with hz | hz
    · exact ((spectrum.mem_iff.mp hz) (spectrum.mem_resolventSet_iff.mp hinv)).elim
    · have h₁ := (le_div_iff₀ (sub_pos.mpr h)).mp (hz.trans hbound)
      have h₂ : (‖z‖ - 1) / ε ≤ C := by
        calc
          (‖z‖ - 1) / ε = (1 / ε) * (‖z‖ - 1) := by ring
          _ ≤ C := h₁
      linarith [(div_le_iff₀ hε).mp h₂]
  · linarith [mul_nonneg hC₀ hε.le]

/-- The forward Kreiss bound for square complex matrices in the Euclidean operator norm. -/
theorem matrix_resolvent_le_of_power_bounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {C : ℝ} (hC : ∀ n : ℕ, ‖A ^ n‖ ≤ C)
    {z : ℂ} (hz : 1 < ‖z‖) :
    z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ C / (‖z‖ - 1) := by
  let _ : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ _
  exact resolvent_le_of_power_bounded hC hz

end MathlibExt.Kreiss
