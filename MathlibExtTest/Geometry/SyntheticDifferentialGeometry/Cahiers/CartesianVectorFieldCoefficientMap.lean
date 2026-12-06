/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianVectorFieldCoefficientMap
import Mathlib.Algebra.TrivSqZeroExt.Ideal

open ContDiffTaylor SyntheticDifferentialGeometry.Cahiers
open scoped ContDiff TensorProduct

noncomputable section

namespace CartesianVectorFieldCoefficientMapTest

local notation "E" => EuclideanSpace ℝ (Fin 1)
private abbrev S := smoothFunctions E
private abbrev M (n : ℕ) := Fin n → ℝ
private abbrev W (n : ℕ) := TrivSqZeroExt ℝ (M n)
private abbrev A (n : ℕ) := S ⊗[ℝ] W n
private abbrev aug (n : ℕ) : W n →ₐ[ℝ] ℝ := TrivSqZeroExt.fstHom ℝ ℝ (M n)
private abbrev I (n : ℕ) := RingHom.ker (aug n).toRingHom
private abbrev K (n : ℕ) := RingHom.ker (familyAugmentation (aug n) 1).toRingHom
private local instance (n : ℕ) : CommRing (A n) :=
  Algebra.TensorProduct.instCommRing (A := ↥S)
private abbrev idealModule {T : Type*} [CommRing T] [Algebra ℝ T] (J : Ideal T) : Module ℝ J :=
  inferInstance
private local instance (n : ℕ) : Module ℝ (I n) := idealModule (I n)

private theorem bound (n : ℕ) : I n ^ (1 + 1) = ⊥ := TrivSqZeroExt.kerIdeal_sq ℝ (M n)

private def toIdeal (n : ℕ) : M n ≃ₗ[ℝ] I n where
  toFun v := ⟨TrivSqZeroExt.inr v, rfl⟩
  invFun w := w.val.snd
  left_inv _ := rfl
  right_inv w :=
    Subtype.ext ((TrivSqZeroExt.mem_kerIdeal_iff_inr ℝ (M n) w.val).mp w.property).symm
  map_add' v w := Subtype.ext ((TrivSqZeroExt.inrHom ℝ (M n)).map_add v w)
  map_smul' k v := Subtype.ext ((TrivSqZeroExt.inrHom ℝ (M n)).map_smul k v)

private def b (n : ℕ) : Module.Basis (Fin n) ℝ (I n) := (Pi.basisFun ℝ (Fin n)).map (toIdeal n)
private def e (n : ℕ) (j : Fin n) : W n := TrivSqZeroExt.inr (Pi.single j 1 : M n)

private theorem basis_val (n : ℕ) (j : Fin n) : (b n j).val = e n j := by
  rw [b, Module.Basis.map_apply, Pi.basisFun_apply]
  rfl

private theorem repr_snd (n : ℕ) (w : I n) (j : Fin n) : (b n).repr w j = w.val.snd j := by
  simp only [b, Module.Basis.map_repr]
  exact Pi.basisFun_repr ℝ (Fin n) w.val.snd j

private def merge : M 3 →ₗ[ℝ] M 2 where
  toFun v := Pi.single 0 (2 * v 0 + 3 * v 1)
  map_add' v w := by
    ext j
    fin_cases j <;> simp
    ring
  map_smul' k v := by
    ext j
    fin_cases j <;> simp [smul_eq_mul]
    ring

private def coeff : W 3 →ₐ[ℝ] W 2 := TrivSqZeroExt.map merge

private theorem coeff_aug : (aug 2).comp coeff = aug 3 := by
  ext z
  simp [coeff, aug]

private abbrev T := Algebra.TensorProduct.map (AlgHom.id ℝ S) coeff
private abbrev L := augmentationIdealCoefficientMap (aug 3) (aug 2) coeff coeff_aug
private abbrev Q := tensorAugmentationIdealCoefficientMap (d := 1) (aug 3) (aug 2) coeff coeff_aug
private abbrev mat := LinearMap.toMatrix (b 3) (b 2) L

private theorem killed : coeff (e 3 2) = 0 := by
  apply TrivSqZeroExt.ext <;> simp [coeff, e, merge]

example : e 3 2 ≠ 0 ∧ ¬ Function.Injective coeff := by
  have hn : e 3 2 ≠ 0 := by
    intro h
    simpa [e] using congrArg (fun w : W 3 ↦ w.snd 2) h
  exact ⟨hn, fun inj ↦ hn (inj (killed.trans (map_zero coeff).symm))⟩

private theorem mat_entry (j : Fin 2) (a : Fin 3) :
    mat j a = if j = 0 then (if a = 0 then 2 else if a = 1 then 3 else 0) else 0 := by
  change LinearMap.toMatrix (b 3) (b 2) L j a = _
  rw [LinearMap.toMatrix_apply, repr_snd, augmentationIdealCoefficientMap_val, basis_val]
  fin_cases j <;> fin_cases a <;> norm_num [coeff, e, merge, Pi.single_apply]

private abbrev coord : S := increment (0 : E) 0
private def X (n : ℕ) : A n := coord ⊗ₜ[ℝ] (1 : W n)
private def δ : A 3 :=
  ((coord ^ 2) ⊗ₜ[ℝ] e 3 0) + ((coord + algebraMap ℝ S 3) ⊗ₜ[ℝ] e 3 1) +
    ((coord + algebraMap ℝ S 5) ⊗ₜ[ℝ] e 3 2)
private def two : E := EuclideanSpace.single 0 2

private theorem augment_δ : familyAugmentation (aug 3) 1 δ = 0 := by
  apply Subtype.ext
  funext x
  rw [familyAugmentation_apply]
  simp [δ, e, Subalgebra.tensorEval_tmul, aug]

private def offsets : Fin 1 → K 3 := fun _ ↦ ⟨δ, augment_δ⟩
private abbrev O (n : ℕ) :=
  identityBodyAutOffsetEquiv (d := 1) (aug n) (augmentationUnitBasis (aug n) (b n)) (bound n)
private def u : identityBodyAut (aug 3) 1 := (O 3).symm (Multiplicative.ofAdd offsets)
private def v : identityBodyAut (aug 2) 1 :=
  (O 2).symm (Multiplicative.ofAdd fun j ↦ Q ((O 3 u).toAdd j))
private abbrev fields (n : ℕ) := identityBodyVectorFieldFamilyEquiv (d := 1) (aug n) (b n) (bound n)

private theorem u_X : u.val (X 3) = X 3 + δ := by
  have h := identityBodyAutOffsetEquiv_apply_val (aug 3) (augmentationUnitBasis (aug 3) (b 3))
    (bound 3) u 0
  change ((O 3 u).toAdd 0).val = u.val (X 3) - X 3 at h
  rw [show O 3 u = Multiplicative.ofAdd offsets from (O 3).apply_symm_apply _] at h
  exact (eq_add_of_sub_eq h.symm).trans (add_comm δ (X 3))

private theorem source_read (a : Fin 3) :
    (fields 3 u).toAdd a two 0 = if a = 0 then 4 else if a = 1 then 5 else 7 := by
  rw [identityBodyVectorFieldFamilyEquiv_apply, repr_snd]
  change (S.tensorEval (W 3) two ((O 3 u).toAdd 0).val).snd a = _
  rw [show O 3 u = Multiplicative.ofAdd offsets from (O 3).apply_symm_apply _]
  change (S.tensorEval (W 3) two δ).snd a = _
  fin_cases a <;> norm_num [δ, e, coord, increment, two, Subalgebra.tensorEval_tmul,
    smul_eq_mul, Pi.single_apply]

-- Both surviving source fields and the field in the kernel are independently nonzero.
example : (fields 3 u).toAdd 0 two 0 = 4 ∧ (fields 3 u).toAdd 1 two 0 = 5 ∧
    (fields 3 u).toAdd 2 two 0 = 7 := by
  simp [source_read]

private theorem v_X : v.val (X 2) = T (u.val (X 3)) :=
  coefficientMapOffsets_coordinate (aug 3) (aug 2) coeff coeff_aug
    (b 3) (b 2) (bound 3) (bound 2) u 0

example : v.val (X 2) = T (X 3 + δ) := by
  rw [v_X, u_X]

private theorem v_X_fromOffsets : v.val (X 2) = X 2 + T δ := by
  have h := identityBodyAutOffsetEquiv_apply_val (aug 2) (augmentationUnitBasis (aug 2) (b 2))
    (bound 2) v 0
  change ((O 2 v).toAdd 0).val = v.val (X 2) - X 2 at h
  rw [show O 2 v = Multiplicative.ofAdd (fun j ↦ Q ((O 3 u).toAdd j)) from
    (O 2).apply_symm_apply _] at h
  change T ((O 3 u).toAdd 0).val = v.val (X 2) - X 2 at h
  rw [show O 3 u = Multiplicative.ofAdd offsets from (O 3).apply_symm_apply _] at h
  exact (eq_add_of_sub_eq h.symm).trans (add_comm (T δ) (X 2))

-- The target offset reconstruction preserves the body and evaluates the mapped tensor directly.
private theorem direct_read : (S.tensorEval (W 2) two (v.val (X 2))).fst = 2 ∧
    (S.tensorEval (W 2) two (v.val (X 2))).snd 0 = 23 ∧
    (S.tensorEval (W 2) two (v.val (X 2))).snd 1 = 0 := by
  rw [v_X_fromOffsets, map_add]
  rw [show S.tensorEval (W 2) two (T δ) = coeff (S.tensorEval (W 3) two δ) from
    AlgHom.congr_fun (S.tensorEval_comp_map_coeff coeff two) δ]
  norm_num [coeff, merge, X, δ, e, coord, increment, two, Subalgebra.tensorEval_tmul,
    smul_eq_mul, Pi.single_apply]

private theorem target_field_read (j : Fin 2) :
    (fields 2 v).toAdd j two 0 = (S.tensorEval (W 2) two (v.val (X 2))).snd j := by
  rw [identityBodyVectorFieldFamilyEquiv_apply, repr_snd]
  change (S.tensorEval (W 2) two ((O 2 v).toAdd 0).val).snd j = _
  rw [identityBodyAutOffsetEquiv_apply_val]
  change (S.tensorEval (W 2) two (v.val (X 2) - X 2)).snd j = _
  rw [map_sub, TrivSqZeroExt.snd_sub, Pi.sub_apply]
  have hzero : (S.tensorEval (W 2) two (X 2)).snd j = 0 := by
    simp [X]
  rw [hzero, sub_zero]

example : (S.tensorEval (W 2) two (v.val (X 2))).fst = 2 ∧
    (fields 2 v).toAdd 0 two 0 = 23 ∧ (fields 2 v).toAdd 1 two 0 = 0 := by
  rw [target_field_read, target_field_read]
  exact direct_read

-- The matrix comparison reads the same two target fields from the actual target automorphism.
example (j : Fin 2) : (fields 2 v).toAdd j two 0 = if j = 0 then 23 else 0 := by
  have h := identityBodyVectorFieldFamilyEquiv_coefficientMapOffsets (aug 3) (aug 2)
    coeff coeff_aug (b 3) (b 2) (bound 3) (bound 2) u j two 0
  change (fields 2 v).toAdd j two 0 = ∑ a, mat j a * (fields 3 u).toAdd a two 0 at h
  rw [h]
  fin_cases j <;> norm_num [Fin.sum_univ_succ, mat_entry, source_read]

end CartesianVectorFieldCoefficientMapTest
