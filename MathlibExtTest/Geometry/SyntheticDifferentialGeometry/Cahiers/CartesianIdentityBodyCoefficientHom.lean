/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianIdentityBodyCoefficientHom
import Mathlib.Algebra.TrivSqZeroExt.Ideal

open ContDiffTaylor SyntheticDifferentialGeometry.Cahiers
open scoped ContDiff TensorProduct

noncomputable section

namespace CartesianIdentityBodyCoefficientHomTest

local notation "E" => EuclideanSpace ℝ (Fin 1)
private abbrev S := smoothFunctions E
private abbrev M (n : ℕ) := Fin n → ℝ
private abbrev W (n : ℕ) := TrivSqZeroExt ℝ (M n)
private abbrev A (n : ℕ) := S ⊗[ℝ] W n
private abbrev aug (n : ℕ) : W n →ₐ[ℝ] ℝ := TrivSqZeroExt.fstHom ℝ ℝ (M n)
private abbrev I (n : ℕ) := RingHom.ker (aug n).toRingHom
private local instance (n : ℕ) : CommRing (A n) :=
  Algebra.TensorProduct.instCommRing (A := ↥S)
private abbrev idealModule {B : Type*} [CommRing B] [Algebra ℝ B] (J : Ideal B) : Module ℝ J :=
  inferInstance
private local instance (n : ℕ) : Module ℝ (I n) := idealModule (I n)

private theorem bound (n : ℕ) : I n ^ (1 + 1) = ⊥ := TrivSqZeroExt.kerIdeal_sq ℝ (M n)

private def ideal (n : ℕ) : M n ≃ₗ[ℝ] I n where
  toFun v := ⟨TrivSqZeroExt.inr v, rfl⟩
  invFun w := w.val.snd
  left_inv _ := rfl
  right_inv w :=
    Subtype.ext ((TrivSqZeroExt.mem_kerIdeal_iff_inr ℝ (M n) w.val).mp w.property).symm
  map_add' v w := Subtype.ext ((TrivSqZeroExt.inrHom ℝ (M n)).map_add v w)
  map_smul' k v := Subtype.ext ((TrivSqZeroExt.inrHom ℝ (M n)).map_smul k v)

private def b (n : ℕ) : Module.Basis (Fin n) ℝ (I n) := (Pi.basisFun ℝ (Fin n)).map (ideal n)
private abbrev B (n : ℕ) := augmentationUnitBasis (aug n) (b n)
private abbrev O (n : ℕ) := identityBodyAutOffsetEquiv (d := 1) (aug n) (B n) (bound n)
private abbrev fields (n : ℕ) := identityBodyVectorFieldFamilyEquiv (d := 1) (aug n) (b n) (bound n)
private abbrev G (n : ℕ) := identityBodyAut (aug n) 1
private def X (n : ℕ) : A n := (increment (0 : E) 0) ⊗ₜ[ℝ] (1 : W n)
private def τ {n : ℕ} (w : W n) : A n := (1 : S) ⊗ₜ[ℝ] w
private def two : E := EuclideanSpace.single 0 2

private def translate {n : ℕ} (m : M n) : G n := (O n).symm (Multiplicative.ofAdd fun _ ↦
  ⟨τ (TrivSqZeroExt.inr m), by
    change familyAugmentation (aug n) 1 _ = 0
    apply Subtype.ext
    funext x
    rw [familyAugmentation_apply]
    simp [τ, aug]⟩)

private theorem translate_X {n : ℕ} (m : M n) :
    (translate m).val (X n) = X n + τ (TrivSqZeroExt.inr m) := by
  have h := identityBodyAutOffsetEquiv_apply_val (aug n) (B n) (bound n) (translate m) 0
  change ((O n (translate m)).toAdd 0).val = (translate m).val (X n) - X n at h
  unfold translate at h
  rw [MulEquiv.apply_symm_apply] at h
  exact (eq_add_of_sub_eq h.symm).trans (add_comm _ _)

private def merge : M 3 →ₗ[ℝ] M 2 where
  toFun m := Pi.single 0 (2 * m 0 + 3 * m 1)
  map_add' m v := by
    ext j
    fin_cases j <;> simp
    ring
  map_smul' k m := by
    ext j
    fin_cases j <;> simp [smul_eq_mul]
    ring

private def reweight : M 2 →ₗ[ℝ] M 2 where
  toFun m j := if j = 0 then m 1 else 5 * m 0
  map_add' m v := by
    ext j
    fin_cases j <;> simp
    ring
  map_smul' k m := by
    ext j
    fin_cases j <;> simp [smul_eq_mul]
    ring

private abbrev η : W 3 →ₐ[ℝ] W 2 := TrivSqZeroExt.map merge
private abbrev θ : W 2 →ₐ[ℝ] W 2 := TrivSqZeroExt.map reweight
private theorem η_aug : (aug 2).comp η = aug 3 := by ext w; simp [aug]
private theorem θ_aug : (aug 2).comp θ = aug 2 := by ext w; simp [aug]
private theorem comp_aug : (aug 2).comp (θ.comp η) = aug 3 := by
  rw [← AlgHom.comp_assoc, θ_aug, η_aug]

private abbrev H {m n : ℕ} (f : W m →ₐ[ℝ] W n) (hf : (aug n).comp f = aug m) : G m →* G n :=
  identityBodyCoefficientHom (d := 1) (aug m) (aug n) f hf (b m) (b n) (bound m) (bound n)

private theorem image_X {m n : ℕ} (f : W m →ₐ[ℝ] W n) (hf : (aug n).comp f = aug m)
    (u : G m) (w : W m) (hu : u.val (X m) = X m + τ w) :
    (H f hf u).val (X n) = X n + τ (f w) := by
  have hs := identityBodyAutOffsetEquiv_apply_val (aug m) (B m) (bound m) u 0
  change ((O m u).toAdd 0).val = u.val (X m) - X m at hs
  rw [hu, add_sub_cancel_left] at hs
  let t := fun i ↦ tensorAugmentationIdealCoefficientMap (aug m) (aug n) f hf ((O m u).toAdd i)
  let v := (O n).symm (Multiplicative.ofAdd t)
  have ht := identityBodyAutOffsetEquiv_apply_val (aug n) (B n) (bound n) v 0
  change ((O n v).toAdd 0).val = v.val (X n) - X n at ht
  rw [show O n v = Multiplicative.ofAdd t from (O n).apply_symm_apply _] at ht
  change (Algebra.TensorProduct.map (AlgHom.id ℝ S) f) ((O m u).toAdd 0).val = _ at ht
  rw [hs, τ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at ht
  change v.val (X n) = _
  exact (eq_add_of_sub_eq ht.symm).trans (add_comm _ _)

private theorem mul_X {n : ℕ} (u v : G n) (w z : W n)
    (hu : u.val (X n) = X n + τ w) (hv : v.val (X n) = X n + τ z) :
    (u * v).val (X n) = X n + τ (w + z) := by
  have hfix : u.val (τ z) = τ z :=
    AlgHom.congr_fun ((mem_identityBodyAut (aug n) u.val).mp u.property).1 z
  change u.val (v.val (X n)) = _
  rw [hv, map_add, hu, hfix, add_assoc]
  exact congrArg (fun t : A n ↦ X n + t) (TensorProduct.tmul_add _ _ _).symm

private theorem field_read {n : ℕ} (u : G n) (w : W n) (j : Fin n)
    (h : u.val (X n) = X n + τ w) : (fields n u).toAdd j two 0 = w.snd j := by
  rw [identityBodyVectorFieldFamilyEquiv_apply]
  have hc (z : I n) : (b n).repr z j = z.val.snd j := by
    simp only [b, Module.Basis.map_repr]
    exact Pi.basisFun_repr ℝ (Fin n) z.val.snd j
  rw [hc]
  change (S.tensorEval (W n) two ((O n u).toAdd 0).val).snd j = _
  rw [identityBodyAutOffsetEquiv_apply_val]
  change (S.tensorEval (W n) two (u.val (X n) - X n)).snd j = _
  rw [h, add_sub_cancel_left]
  simp [τ]

private def a : M 3 := fun j ↦ if j = 0 then 1 else if j = 1 then 2 else 5
private def c : M 3 := fun j ↦ if j = 0 then 3 else if j = 1 then 4 else 7
private def u := translate a
private def v := translate c
private def kill := translate (Pi.single (2 : Fin 3) 1 : M 3)

private theorem first_X : (H η η_aug u).val (X 2) = X 2 + τ (η (TrivSqZeroExt.inr a)) :=
  image_X η η_aug u _ (translate_X a)
private theorem second_X : (H η η_aug v).val (X 2) = X 2 + τ (η (TrivSqZeroExt.inr c)) :=
  image_X η η_aug v _ (translate_X c)

example : (fields 2 (H η η_aug u)).toAdd 0 two 0 = 8 ∧
    (fields 2 (H η η_aug v)).toAdd 0 two 0 = 18 ∧ (fields 3 kill).toAdd 2 two 0 = 1 := by
  rw [field_read _ _ 0 first_X, field_read _ _ 0 second_X,
    field_read kill _ 2 (translate_X (Pi.single (2 : Fin 3) 1 : M 3))]
  norm_num [merge, a, c]

example : H η η_aug kill = 1 := by
  apply (identityBodyCoefficientHom_eq_one_iff (aug 3) (aug 2) η η_aug (b 3) (b 2)
    (bound 3) (bound 2) kill).2
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have hz := identityBodyAutOffsetEquiv_apply_val (aug 3) (B 3) (bound 3) kill 0
  change ((O 3 kill).toAdd 0).val = kill.val (X 3) - X 3 at hz
  rw [show kill.val (X 3) = X 3 + τ (TrivSqZeroExt.inr (Pi.single (2 : Fin 3) 1 : M 3)) from
    translate_X _, add_sub_cancel_left] at hz
  rw [hz, τ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have h : η (TrivSqZeroExt.inr (Pi.single (2 : Fin 3) 1 : M 3)) = 0 := by
    apply TrivSqZeroExt.ext <;> simp [merge]
  rw [h, TensorProduct.tmul_zero]

-- Compute both product paths using the native product and independent coordinate images.
example : (fields 2 (H η η_aug (u * v))).toAdd 0 two 0 = 26 ∧
    (fields 2 (H η η_aug u * H η η_aug v)).toAdd 0 two 0 = 26 := by
  have h₁ := image_X η η_aug (u * v) _ (mul_X u v _ _ (translate_X a) (translate_X c))
  have h₂ := mul_X (H η η_aug u) (H η η_aug v) _ _ first_X second_X
  rw [field_read _ _ 0 h₁, field_read _ _ 0 h₂]
  norm_num [merge, a, c]

-- Compute both coefficient-composition paths without using the homomorphism composition law.
example : (fields 2 (H θ θ_aug (H η η_aug u))).toAdd 1 two 0 = 40 ∧
    (fields 2 (H (θ.comp η) comp_aug u)).toAdd 1 two 0 = 40 := by
  have h₁ := image_X θ θ_aug (H η η_aug u) _ first_X
  have h₂ := image_X (θ.comp η) comp_aug u _ (translate_X a)
  rw [field_read _ _ 1 h₁, field_read _ _ 1 h₂]
  norm_num [merge, reweight, a]

example : H θ θ_aug (H η η_aug u) = H (θ.comp η) comp_aug u :=
  DFunLike.congr_fun (identityBodyCoefficientHom_comp (d := 1) (aug 3) (aug 2) η η_aug
    (b 3) (b 2) (bound 3) (bound 2) (aug 2) θ θ_aug (b 2) (bound 2)) u

example : H (AlgHom.id ℝ (W 3)) (AlgHom.comp_id (aug 3)) u = u :=
  DFunLike.congr_fun (identityBodyCoefficientHom_id (d := 1) (aug 3) (b 3) (bound 3)) u

end CartesianIdentityBodyCoefficientHomTest
