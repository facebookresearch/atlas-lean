/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.ActiveContractionTensor
import Mathlib.Tactic.NormNum

/-!
# Tests for the active contraction tensor of smooth muscle

The instance `V = Fin 3 → ℝ` with the standard basis, stretches `2`, `2`, `1 / 4`
and `lambdaA = 2` exercises the dual-basis pairing on and off the diagonal, the
rank-one expansion of `Fa`, `det Fa = 1`, the transverse stretch identity
`1 / 4 = 2 ^ (-2 : ℤ)`, and the refined expansion applied to the transverse fibre.

A second instance over the same space uses the non-orthogonal fibre basis `b₂`
with fibre vectors `![1, 0, 0]`, `![1, 1, 0]`, `![0, 0, 1]`, the same stretches with
`lambdaA = 2`, a shear elastic part `Fe` with `det Fe = 1` and `Fe ≠ id`, and
`F = Fe.comp Fa₂`, so that `det F = 1` follows from the factors. It exercises the
same conclusions where orthogonality fails and the decomposition is nontrivial.

Source: J. Stålhand, A. Klarbring and G. A. Holzapfel,
"A mechanochemical 3D continuum model for smooth muscle contraction under finite strains",
Journal of Theoretical Biology 268 (2011), 120–130,
https://doi.org/10.1016/j.jtbi.2010.10.008. Numbering follows the accepted
manuscript, HAL hal-00642436, Section 2.2, pp. 9–11, decomposition (3)
and equations (4)–(9). Positivity of `lambdaA` is the page's condition.
-/

namespace DomainsTest.Biology.ActiveContractionTensor

open Domains.Biology.Physiology.ActiveContractionTensor

private noncomputable def b : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) :=
  Pi.basisFun ℝ (Fin 3)

private noncomputable def collagen : Fin 2 → (Fin 3 → ℝ) := fun i => b i.castSucc

private noncomputable def stretch : Fin 3 → ℝ := fun i => if i = 2 then 1 / 4 else 2

private noncomputable def Fa : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  Matrix.toLin b b (Matrix.diagonal stretch)

private theorem stretch_zero : stretch 0 = 2 := by simp [stretch]

private theorem stretch_one : stretch 1 = 2 := by simp [stretch]

private theorem stretch_two : stretch 2 = 1 / 4 := by simp [stretch]

private theorem h_collagen :
    ∀ i : Fin 2, ∃ t : ℝ, t ≠ 0 ∧ b i.castSucc = t • collagen i := by
  intro i
  exact ⟨1, one_ne_zero, by simp [collagen]⟩

private theorem h_transverse :
    b 2 ∉ Submodule.span ℝ ({b 0, b 1} : Set (Fin 3 → ℝ)) := by
  intro hmem
  rw [Submodule.mem_span_pair] at hmem
  obtain ⟨a, c, h⟩ := hmem
  have h20 : b.dualBasis 2 (b 0) = 0 := by simp
  have h21 : b.dualBasis 2 (b 1) = 0 := by simp
  have h22 : b.dualBasis 2 (b 2) = 1 := by simp
  have hcon := congrArg (b.dualBasis 2) h
  simp only [map_add, map_smul, h20, h21, h22, smul_zero, add_zero] at hcon
  exact zero_ne_one hcon

private theorem h_directions (i : Fin 3) : Fa (b i) = stretch i • b i := by
  simp only [Fa, Matrix.toLin_self, Matrix.diagonal_apply, Fin.sum_univ_three]
  fin_cases i <;> simp

private theorem h_detF : LinearMap.det Fa = 1 := by
  have h : stretch 0 * stretch 1 * stretch 2 = 1 := by
    rw [stretch_zero, stretch_one, stretch_two]
    norm_num
  rw [← LinearMap.det_toMatrix b Fa]
  simp only [Fa, LinearMap.toMatrix_toLin, Matrix.det_diagonal, Fin.prod_univ_three]
  exact h

private theorem h_decomposition : Fa = LinearMap.id.comp Fa :=
  (LinearMap.id_comp Fa).symm

private theorem concrete_facts :
    (∀ i j : Fin 3, b.dualBasis i (b j) = if i = j then 1 else 0) ∧
    Fa = stretch 0 • (b.dualBasis 0).smulRight (b 0) +
      stretch 1 • (b.dualBasis 1).smulRight (b 1) +
      stretch 2 • (b.dualBasis 2).smulRight (b 2) ∧
    LinearMap.det Fa = 1 ∧
    stretch 2 = (2 : ℝ) ^ (-2 : ℤ) ∧
    Fa = (2 : ℝ) • (b.dualBasis 0).smulRight (b 0) +
      (2 : ℝ) • (b.dualBasis 1).smulRight (b 1) +
      ((2 : ℝ) ^ (-2 : ℤ)) • (b.dualBasis 2).smulRight (b 2) :=
  active_contraction_tensor _ b collagen h_collagen h_transverse Fa LinearMap.id Fa
    stretch 2 h_decomposition h_directions stretch_zero stretch_one two_pos h_detF
    LinearMap.det_id

private theorem concrete_dual_values :
    b.dualBasis 0 (b 1) = 0 ∧ b.dualBasis 2 (b 2) = 1 := by
  have h := concrete_facts.1
  constructor
  · rw [h 0 1]; simp
  · rw [h 2 2]; simp

private theorem concrete_power_value : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by
  norm_num

private theorem concrete_stretch_value : stretch 2 = (2 : ℝ) ^ (-2 : ℤ) :=
  concrete_facts.2.2.2.1

private theorem concrete_refined_expansion :
    Fa = (2 : ℝ) • (b.dualBasis 0).smulRight (b 0) +
      (2 : ℝ) • (b.dualBasis 1).smulRight (b 1) +
      ((2 : ℝ) ^ (-2 : ℤ)) • (b.dualBasis 2).smulRight (b 2) :=
  concrete_facts.2.2.2.2

private theorem concrete_Fa_transverse :
    Fa (b 2) = ((2 : ℝ) ^ (-2 : ℤ)) • b 2 := by
  have hdual := concrete_facts.1
  have h0 : b.dualBasis 0 (b 2) = 0 := by rw [hdual 0 2]; simp
  have h1 : b.dualBasis 1 (b 2) = 0 := by rw [hdual 1 2]; simp
  have h2 : b.dualBasis 2 (b 2) = 1 := by rw [hdual 2 2]; simp
  rw [concrete_refined_expansion]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    h0, h1, h2, zero_smul, one_smul, smul_zero, add_zero, zero_add]

private noncomputable def A : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 1, 1, 0; 0, 0, 1]

private noncomputable def v : Fin 3 → (Fin 3 → ℝ) := A.row

private theorem detA : A.det = 1 := by simp [A, Matrix.det_fin_three]

private theorem hli : LinearIndependent ℝ v :=
  Matrix.linearIndependent_rows_of_det_ne_zero (by rw [detA]; exact one_ne_zero)

private theorem hexpand (x : Fin 3 → ℝ) :
    x = (x 0 - x 1) • v 0 + x 1 • v 1 + x 2 • v 2 := by
  ext j
  fin_cases j <;> simp [v, A]

private theorem hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
  intro x _
  rw [hexpand x]
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)

private noncomputable def b₂ : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) :=
  Module.Basis.mk hli hsp

private theorem b₂_eq_v (i : Fin 3) : b₂ i = v i :=
  Module.Basis.mk_apply hli hsp i

private noncomputable def collagen₂ : Fin 2 → (Fin 3 → ℝ) := fun i => b₂ i.castSucc

private noncomputable def stretch₂ : Fin 3 → ℝ := fun i => if i = 2 then 1 / 4 else 2

private noncomputable def Fa₂ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  Matrix.toLin b₂ b₂ (Matrix.diagonal stretch₂)

private noncomputable def shearMat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 0; 0, 1, 0; 0, 0, 1]

private noncomputable def Fe : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  Matrix.toLin b b shearMat

private theorem stretch₂_zero : stretch₂ 0 = 2 := by simp [stretch₂]

private theorem stretch₂_one : stretch₂ 1 = 2 := by simp [stretch₂]

private theorem h_collagen₂ :
    ∀ i : Fin 2, ∃ t : ℝ, t ≠ 0 ∧ b₂ i.castSucc = t • collagen₂ i := by
  intro i
  exact ⟨1, one_ne_zero, by simp [collagen₂]⟩

private theorem h_transverse₂ :
    b₂ 2 ∉ Submodule.span ℝ ({b₂ 0, b₂ 1} : Set (Fin 3 → ℝ)) := by
  intro hmem
  rw [Submodule.mem_span_pair] at hmem
  obtain ⟨a, c, h⟩ := hmem
  have h20 : b₂.dualBasis 2 (b₂ 0) = 0 := by rw [Module.Basis.dualBasis_apply_self b₂]; simp
  have h21 : b₂.dualBasis 2 (b₂ 1) = 0 := by rw [Module.Basis.dualBasis_apply_self b₂]; simp
  have h22 : b₂.dualBasis 2 (b₂ 2) = 1 := by rw [Module.Basis.dualBasis_apply_self b₂]; simp
  have hcon := congrArg (b₂.dualBasis 2) h
  simp only [map_add, map_smul, h20, h21, h22, smul_zero, add_zero] at hcon
  exact zero_ne_one hcon

private theorem h_directions₂ (i : Fin 3) : Fa₂ (b₂ i) = stretch₂ i • b₂ i := by
  simp only [Fa₂, Matrix.toLin_self, Matrix.diagonal_apply, Fin.sum_univ_three]
  fin_cases i <;> simp

private theorem h_detFa₂ : LinearMap.det Fa₂ = 1 := by
  have h : stretch₂ 0 * stretch₂ 1 * stretch₂ 2 = 1 := by
    simp only [stretch₂]
    norm_num
  rw [← LinearMap.det_toMatrix b₂ Fa₂]
  simp only [Fa₂, LinearMap.toMatrix_toLin, Matrix.det_diagonal, Fin.prod_univ_three]
  exact h

private theorem h_detFe : LinearMap.det Fe = 1 := by
  rw [← LinearMap.det_toMatrix b Fe]
  simp only [Fe, LinearMap.toMatrix_toLin, Matrix.det_fin_three]
  simp [shearMat]

private theorem h_detF₂ : LinearMap.det (Fe.comp Fa₂) = 1 := by
  rw [LinearMap.det_comp, h_detFe, h_detFa₂, mul_one]

private theorem Fe_ne_id : Fe ≠ LinearMap.id := by
  intro hcon
  have h1 : Fe (b 1) = b 1 := by rw [hcon]; rfl
  have hFe : Fe (b 1) = b 0 + b 1 := by
    simp only [Fe, Matrix.toLin_self, Fin.sum_univ_three]
    simp [shearMat]
  have hpair := concrete_facts.1
  have h00 : b.dualBasis 0 (b 0) = 1 := by rw [hpair 0 0]; simp
  have h01 : b.dualBasis 0 (b 1) = 0 := by rw [hpair 0 1]; simp
  have hcon2 := congrArg (b.dualBasis 0) (hFe.symm.trans h1)
  simp only [map_add, h00, h01, add_zero] at hcon2
  exact one_ne_zero hcon2

private theorem concrete_facts₂ :
    (∀ i j : Fin 3, b₂.dualBasis i (b₂ j) = if i = j then 1 else 0) ∧
    Fa₂ = stretch₂ 0 • (b₂.dualBasis 0).smulRight (b₂ 0) +
      stretch₂ 1 • (b₂.dualBasis 1).smulRight (b₂ 1) +
      stretch₂ 2 • (b₂.dualBasis 2).smulRight (b₂ 2) ∧
    LinearMap.det Fa₂ = 1 ∧
    stretch₂ 2 = (2 : ℝ) ^ (-2 : ℤ) ∧
    Fa₂ = (2 : ℝ) • (b₂.dualBasis 0).smulRight (b₂ 0) +
      (2 : ℝ) • (b₂.dualBasis 1).smulRight (b₂ 1) +
      ((2 : ℝ) ^ (-2 : ℤ)) • (b₂.dualBasis 2).smulRight (b₂ 2) :=
  active_contraction_tensor _ b₂ collagen₂ h_collagen₂ h_transverse₂ (Fe.comp Fa₂) Fe Fa₂
    stretch₂ 2 rfl h_directions₂ stretch₂_zero stretch₂_one two_pos h_detF₂ h_detFe

private theorem concrete_dual_values₂ :
    b₂.dualBasis 0 (b₂ 1) = 0 ∧ b₂.dualBasis 2 (b₂ 2) = 1 := by
  have h := concrete_facts₂.1
  constructor
  · rw [h 0 1]; simp
  · rw [h 2 2]; simp

private theorem nonorthogonal_witness :
    (b₂ 1) 0 = 1 ∧ b₂.dualBasis 0 (b₂ 1) = 0 := by
  constructor
  · rw [b₂_eq_v]
    simp [v, A]
  · exact concrete_dual_values₂.1

private theorem concrete_stretch_value₂ : stretch₂ 2 = (2 : ℝ) ^ (-2 : ℤ) :=
  concrete_facts₂.2.2.2.1

private theorem concrete_refined_expansion₂ :
    Fa₂ = (2 : ℝ) • (b₂.dualBasis 0).smulRight (b₂ 0) +
      (2 : ℝ) • (b₂.dualBasis 1).smulRight (b₂ 1) +
      ((2 : ℝ) ^ (-2 : ℤ)) • (b₂.dualBasis 2).smulRight (b₂ 2) :=
  concrete_facts₂.2.2.2.2

private theorem concrete_Fa_transverse₂ :
    Fa₂ (b₂ 2) = ((2 : ℝ) ^ (-2 : ℤ)) • b₂ 2 := by
  have hdual := concrete_facts₂.1
  have h0 : b₂.dualBasis 0 (b₂ 2) = 0 := by rw [hdual 0 2]; simp
  have h1 : b₂.dualBasis 1 (b₂ 2) = 0 := by rw [hdual 1 2]; simp
  have h2 : b₂.dualBasis 2 (b₂ 2) = 1 := by rw [hdual 2 2]; simp
  rw [concrete_refined_expansion₂]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    h0, h1, h2, zero_smul, one_smul, smul_zero, add_zero, zero_add]

end DomainsTest.Biology.ActiveContractionTensor
