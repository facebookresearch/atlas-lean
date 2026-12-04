/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Steering.BellDiagonal

/-! Clients of the two-projective steering criterion for the maximally mixed
state and the singlet, with a nonphysical correlation matrix as a control. -/

open scoped ComplexOrder
open Matrix QuantumInformation.Circuit QuantumInformation.Finite QuantumInformation.Steering

noncomputable section

private abbrev Correlation := Matrix (Fin 3) (Fin 3) ℝ
private abbrev TwoQubitIndex := Fin 2 × Fin 2
private abbrev Direction := EuclideanSpace ℝ (Fin 3)

private lemma eigenvalues₀_scalar (c : ℝ) {A : Correlation} (hA : A.IsHermitian)
    (hscalar : A = c • (1 : Correlation)) (i : Fin 3) :
    hA.eigenvalues₀ i = c := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 3,
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))).symm j = i :=
    Equiv.surjective _ i
  suffices h : hA.eigenvalues j = c by
    rw [Matrix.IsHermitian.eigenvalues, hj] at h
    exact h
  let v := hA.eigenvectorBasis j
  have hv : A *ᵥ ⇑v = c • ⇑v := by rw [hscalar, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hinner : inner ℝ v (c • v) = c := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 j]
    ring
  rw [hA.eigenvalues_eq]
  change RCLike.re (star ⇑v ⬝ᵥ (A *ᵥ ⇑v)) = c
  rw [hv]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hinner
  exact hinner

private lemma bellDensity_zero :
    bellDensity 0 = (1 / 4 : ℝ) • (1 : Matrix TwoQubitIndex TwoQubitIndex ℂ) := by
  ext i j
  simp [bellDensity, Complex.real_smul]

private lemma zero_physical : (bellDensity 0).PosSemidef := by
  rw [bellDensity_zero]
  exact Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 4)

private lemma zero_spectrum (i : Fin 3) : correlationEigenvalues 0 i = 0 := by
  exact eigenvalues₀_scalar 0 _ (by simp) i

-- The maximally mixed state is unsteerable for every pair of projective directions.
private theorem zero_unsteerable (e f : Direction) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
    IsLHS (conditionalAssemblage 0 zero_physical e f he hf) := by
  by_contra hn
  have h := (twoProjectiveSteerable_iff 0 zero_physical).mp ⟨e, f, he, hf, hn⟩
  norm_num [zero_spectrum] at h

private def singletVector : TwoQubitIndex → ℂ :=
  fun ij => if ij = (0, 1) then 1 else if ij = (1, 0) then -1 else 0

private lemma singlet_density :
    bellDensity (-1) = (1 / 2 : ℝ) • Matrix.vecMulVec singletVector (star singletVector) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [bellDensity, pauliMatrix, Matrix.kronecker, Matrix.kroneckerMap,
      Fin.sum_univ_three, Matrix.one_apply, singletVector, Matrix.vecMulVec, Complex.real_smul]

private lemma singlet_physical : (bellDensity (-1)).PosSemidef := by
  rw [singlet_density]
  exact (Matrix.posSemidef_vecMulVec_self_star singletVector).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)

private lemma singlet_spectrum (i : Fin 3) : correlationEigenvalues (-1) i = 1 := by
  exact eigenvalues₀_scalar 1 _ (by simp) i

-- The singlet is steerable. The criterion supplies directions with no local hidden-state model.
private theorem singlet_steerable : ∃ (e f : Direction) (he : ‖e‖ = 1) (hf : ‖f‖ = 1),
    ¬ IsLHS (conditionalAssemblage (-1) singlet_physical e f he hf) := by
  apply (twoProjectiveSteerable_iff (-1) singlet_physical).mpr
  norm_num [singlet_spectrum]

private def axis : Direction := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private lemma axis_unit : ‖axis‖ = 1 := by simp [axis]

private def zeroAssemblage : Assemblage Bool Bool (Fin 2) :=
  conditionalAssemblage 0 zero_physical axis axis axis_unit axis_unit

private lemma zero_sigma (x a : Bool) :
    zeroAssemblage.sigma x a = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold zeroAssemblage
  rw [conditionalAssemblage_sigma, bellDensity_zero]
  cases x <;> cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [axis, PiLp.single_apply, PiLp.smul_apply, Complex.real_smul, Matrix.kronecker,
      Matrix.kroneckerMap, partialTraceRight, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply]

private lemma zero_marginal :
    zeroAssemblage.marginal false = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold zeroAssemblage
  rw [conditionalAssemblage_marginal, bellDensity_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [partialTraceRight, Fin.sum_univ_two, Complex.real_smul]

-- The reverse bridge regroups a geometric family of positive hidden operators.
private theorem geometric_family_isLHS : IsLHS zeroAssemblage := by
  let w (n : ℕ) := (1 / 2 : ℝ) * (1 / 2) ^ n
  have hw : HasSum w 1 := by
    convert hasSum_geometric_two.mul_left (1 / 2 : ℝ) using 1
    norm_num
  let σ (n : ℕ) := w n • zeroAssemblage.marginal false
  have hs : HasSum σ (zeroAssemblage.marginal false) := by
    simpa only [one_smul] using hw.smul_const (zeroAssemblage.marginal false)
  apply (isLHS_iff_exists_hasSum zeroAssemblage).mpr
  refine ⟨ℕ, σ, fun _ _ _ => 1 / 2, ?_, hs, by norm_num, by norm_num, ?_⟩
  · intro n
    exact (zeroAssemblage.marginal_posSemidef false).smul (by positivity : 0 ≤ w n)
  · intro x a
    rw [zero_sigma]
    simpa only [zero_marginal, smul_smul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
      using hs.const_smul (1 / 2 : ℝ)

private lemma swap_density :
    bellDensity 1 = (1 / 2 : ℝ) •
      (fun i j : TwoQubitIndex => if i = (j.2, j.1) then (1 : ℂ) else 0) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [bellDensity, pauliMatrix, Matrix.kronecker, Matrix.kroneckerMap,
      Fin.sum_univ_three, Matrix.one_apply, Complex.real_smul, Matrix.smul_apply]

-- The opposite identity correlation has the same Gram spectrum but fails the PSD premise.
private theorem opposite_identity_nonphysical : 1 < correlationEigenvalues 1 0 + correlationEigenvalues 1 1 ∧
    ¬ (bellDensity 1).PosSemidef := by
  have h (i : Fin 3) : correlationEigenvalues 1 i = 1 :=
    eigenvalues₀_scalar 1 _ (by simp) i
  refine ⟨by norm_num [h], fun hpsd => ?_⟩
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 singletVector
  have hnegative : star singletVector ⬝ᵥ (bellDensity 1 *ᵥ singletVector) = -1 := by
    rw [swap_density]
    norm_num [singletVector, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.smul_apply, Complex.real_smul]
  rw [hnegative] at hq
  have hre : (0 : ℝ) ≤ -1 := (RCLike.nonneg_iff.mp hq).1
  norm_num at hre
