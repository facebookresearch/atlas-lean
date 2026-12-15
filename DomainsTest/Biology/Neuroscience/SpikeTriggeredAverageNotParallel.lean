/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.SpikeTriggeredAverageNotParallel
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tests for the necessity of elliptical symmetry for the spike-triggered average

Non-vacuity of `exists_spikeTriggeredAverage_not_parallel`: its hypotheses hold for a law that is
not elliptically symmetric, so the theorem is not vacuous. The law `nu` on `ℝ²` has atoms of mass
`2/5` at `±(1, 0)` and of mass `1/10` at `±(0, 1)`. It is centered, has finite second moments (it
has finite support) and the covariance `diag(4/5, 1/5)`, which is positive definite. It is not
elliptically symmetric: if `nu` were the image under an invertible matrix `A` of a spherically
symmetric law `ρ`, the atom of mass `2/5` of `ρ` at `y = A⁻¹ (1, 0)` would have, for each of
the three orthogonal matrices `1`, `-1` and the quarter turn `J`, the atom `O y` of the same mass
(`ρ` is invariant under `O`), and `y`, `-y`, `J y` are three distinct points for `y ≠ 0`, so that
`ρ` would have mass at least `6/5 > 1`.

The theorem then gives a filter and a nonlinearity for which the population spike-triggered
average is not a multiple of `Σ k`.

Sources: L. Paninski, "Convergence properties of three spike-triggered analysis techniques",
Network: Comput. Neural Syst. 14 (2003) 437–464, Theorem 1 and Appendix A.1.
-/

namespace DomainsTest.Biology.Neuroscience.SpikeTriggeredAverageNotParallel

open MeasureTheory Matrix
open WantedExt.Biology.Neuroscience.SpikeTriggeredAverageWanted
open scoped ENNReal

private lemma measurable_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Measurable fun x : Fin 2 → ℝ => M *ᵥ x :=
  (Continuous.matrix_mulVec continuous_const continuous_id).measurable


/-- Four atoms at `±e₀` (mass `2/5` each) and `±e₁` (mass `1/10` each). -/
private noncomputable def nu : Measure (Fin 2 → ℝ) :=
  (10 : ℝ≥0∞)⁻¹ • ((4 : ℝ≥0∞) • Measure.dirac ![1, 0] + (4 : ℝ≥0∞) • Measure.dirac ![-1, 0] +
    Measure.dirac ![0, 1] + Measure.dirac ![0, -1])

private lemma integrable_nu (f : (Fin 2 → ℝ) → ℝ) : Integrable f nu := by
  have h : ∀ a : Fin 2 → ℝ, Integrable f (Measure.dirac a) := fun a =>
    integrable_dirac (eNorm_lt_top)
  simp only [nu]
  rw [integrable_smul_measure (by norm_num) (by norm_num)]
  have h4 : ∀ a : Fin 2 → ℝ, Integrable f ((4 : ℝ≥0∞) • Measure.dirac a) := fun a =>
    (h a).smul_measure (by norm_num)
  exact (((h4 _).add_measure (h4 _)).add_measure (h _)).add_measure (h _)

private lemma integral_nu (f : (Fin 2 → ℝ) → ℝ) :
    ∫ x, f x ∂nu = (4 * f ![1, 0] + 4 * f ![-1, 0] + f ![0, 1] + f ![0, -1]) / 10 := by
  have h : ∀ a : Fin 2 → ℝ, Integrable f (Measure.dirac a) := fun a =>
    integrable_dirac (eNorm_lt_top)
  have h4 : ∀ a : Fin 2 → ℝ, Integrable f ((4 : ℝ≥0∞) • Measure.dirac a) := fun a =>
    (h a).smul_measure (by norm_num)
  have i2 := (h4 ![1, 0]).add_measure (h4 ![-1, 0])
  have i3 := i2.add_measure (h ![0, 1])
  simp only [nu]
  rw [integral_smul_measure, integral_add_measure i3 (h _), integral_add_measure i2 (h _),
    integral_add_measure (h4 _) (h4 _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp
  ring

private instance : IsProbabilityMeasure nu := ⟨by
  simp only [nu, smul_apply, add_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one]
  have : (4 + 4 + 1 + 1 : ℝ≥0∞) = 10 := by norm_num
  rw [this]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma covMatrix_nu : covMatrix nu = diagonal ![4 / 5, 1 / 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [covMatrix, integral_nu] <;> norm_num


private lemma nu_atom : nu {![1, 0]} = 10⁻¹ * 4 := by
  simp [nu, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
    funext_iff, Fin.forall_fin_two]
  norm_num

private lemma not_isElliptical_nu : ¬ IsElliptical nu := by
  rintro ⟨A, hA, ρ, hρ, hν⟩
  have hinv : A⁻¹ * A = 1 := nonsing_inv_mul A hA
  have hAinv : A * A⁻¹ = 1 := mul_nonsing_inv A hA
  set y : Fin 2 → ℝ := A⁻¹ *ᵥ ![1, 0] with hy
  have hAy : A *ᵥ y = ![1, 0] := by rw [hy, mulVec_mulVec, hAinv, one_mulVec]
  have hy0 : y ≠ 0 := fun h => by
    rw [h, mulVec_zero] at hAy
    simpa [funext_iff, Fin.forall_fin_two] using hAy.symm
  have hρy : ρ {y} = 10⁻¹ * 4 := by
    have : nu {![1, 0]} = ρ {y} := by
      rw [hν, Measure.map_apply (measurable_mulVec A) (measurableSet_singleton _)]
      congr 1
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hx
        rw [hy, ← hx, mulVec_mulVec, hinv, one_mulVec]
      · intro hx
        rw [hx, hAy]
    rw [← this, nu_atom]
  have hinvρ : ∀ O : Matrix (Fin 2) (Fin 2) ℝ, O ∈ orthogonalGroup (Fin 2) ℝ →
      ρ {O *ᵥ y} = 10⁻¹ * 4 := by
    intro O hO
    have hO' : O * Oᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hO
    have hOu : IsUnit O.det := isUnit_det_of_right_inverse hO'
    have hOinj : Function.Injective fun x : Fin 2 → ℝ => O *ᵥ x :=
      mulVec_injective_iff_isUnit.2 (isUnit_iff_isUnit_det _ |>.2 hOu)
    have h1 : (ρ.map fun x => O *ᵥ x) {O *ᵥ y} = ρ {y} := by
      rw [Measure.map_apply (measurable_mulVec O) (measurableSet_singleton _)]
      congr 1
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact hOinj.eq_iff
    rw [← hρy, ← h1, hρ O hO]
  have hρuniv : ρ Set.univ = 1 := by
    have h := congrArg (fun m : Measure (Fin 2 → ℝ) => m Set.univ) hν
    simp only [measure_univ] at h
    rw [Measure.map_apply (measurable_mulVec A) MeasurableSet.univ] at h
    simpa using h.symm
  set J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0] with hJ
  have hJo : J ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hJ, Matrix.mul_apply, Fin.sum_univ_two]
  have hno : (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    simp
  have h1 := hinvρ 1 (one_mem _)
  have h2 := hinvρ (-1) hno
  have h3 := hinvρ J hJo
  have hJy : J *ᵥ y = ![-y 1, y 0] := by
    ext i
    fin_cases i <;> simp [hJ, mulVec, dotProduct, Fin.sum_univ_two]
  rw [one_mulVec] at h1
  rw [neg_mulVec, one_mulVec] at h2
  rw [hJy] at h3
  have hy0' : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (by ext i; fin_cases i <;> simp [h.1, h.2])
  have d1 : y ≠ -y := fun h => by
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp at e0 e1
    rcases hy0' with h' | h'
    · apply h'; linarith
    · apply h'; linarith
  have d2 : y ≠ ![-y 1, y 0] := fun h => by
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp at e0 e1
    rcases hy0' with h' | h'
    · apply h'; linarith
    · apply h'; linarith
  have d3 : -y ≠ ![-y 1, y 0] := fun h => by
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp at e0 e1
    rcases hy0' with h' | h'
    · apply h'; linarith
    · apply h'; linarith
  have hsum : ρ ({y} ∪ {-y} ∪ {![-y 1, y 0]}) = 10⁻¹ * 4 + 10⁻¹ * 4 + 10⁻¹ * 4 := by
    rw [measure_union _ (measurableSet_singleton _), measure_union _ (measurableSet_singleton _),
      h1, h2, h3]
    · rw [Set.disjoint_singleton]; exact d1
    · rw [Set.disjoint_union_left, Set.disjoint_singleton, Set.disjoint_singleton]
      exact ⟨d2, d3⟩
  have hle : ρ ({y} ∪ {-y} ∪ {![-y 1, y 0]}) ≤ 1 := hρuniv ▸ measure_mono (Set.subset_univ _)
  rw [hsum] at hle
  have h12 : (10⁻¹ : ℝ≥0∞) * 4 + 10⁻¹ * 4 + 10⁻¹ * 4 = 10⁻¹ * 12 := by ring
  rw [h12, ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)] at hle
  norm_num at hle


/-- The hypotheses of `exists_spikeTriggeredAverage_not_parallel` hold for `nu`, so the theorem
gives a filter and a nonlinearity whose population spike-triggered average is not parallel to
`Σ k`. -/
example : ∃ k : Fin 2 → ℝ, 0 < k ⬝ᵥ covMatrix nu *ᵥ k ∧ ∃ g : ℝ → ℝ, Measurable g ∧
    (∀ s, 0 ≤ g s) ∧ Integrable (fun x => g (k ⬝ᵥ x)) nu ∧
    Integrable (fun x => g (k ⬝ᵥ x) • x) nu ∧ 0 < ∫ x, g (k ⬝ᵥ x) ∂nu ∧
    ∀ c : ℝ, (∫ x, g (k ⬝ᵥ x) ∂nu)⁻¹ • ∫ x, g (k ⬝ᵥ x) • x ∂nu ≠ c • (covMatrix nu *ᵥ k) :=
  exists_spikeTriggeredAverage_not_parallel (n := 2) le_rfl nu
    (fun i => ⟨integrable_nu _, by fin_cases i <;> simp [integral_nu]⟩)
    (fun i j => integrable_nu _)
    (by
      rw [covMatrix_nu, posDef_diagonal_iff]
      intro i
      fin_cases i <;> simp)
    not_isElliptical_nu

end DomainsTest.Biology.Neuroscience.SpikeTriggeredAverageNotParallel
