/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianCoefficientHomLift
import Mathlib.Algebra.TrivSqZeroExt.Ideal

open ContDiffTaylor SyntheticDifferentialGeometry.Cahiers
open scoped ContDiff TensorProduct

noncomputable section

namespace CartesianCoefficientHomLiftTest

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

private theorem translate_offset {n : ℕ} (m : M n) (i : Fin 1) :
    ((O n (translate m)).toAdd i).val = τ (TrivSqZeroExt.inr m) := by
  rw [translate, MulEquiv.apply_symm_apply]
  rfl

private theorem translate_X {n : ℕ} (m : M n) :
    (translate m).val (X n) = X n + τ (TrivSqZeroExt.inr m) := by
  have h := identityBodyAutOffsetEquiv_apply_val (aug n) (B n) (bound n) (translate m) 0
  change ((O n (translate m)).toAdd 0).val = (translate m).val (X n) - X n at h
  rw [translate_offset] at h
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

private def drop : M 3 →ₗ[ℝ] M 2 where
  toFun m j := m (Fin.castLE (by decide : 2 ≤ 3) j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def extend : M 2 →ₗ[ℝ] M 3 where
  toFun m j := if h : j.val < 2 then m ⟨j.val, h⟩ else 0
  map_add' m v := by ext j; fin_cases j <;> simp
  map_smul' k m := by ext j; fin_cases j <;> simp

private theorem retract (v : M 2) : drop (extend v) = v := by
  funext i
  exact dite_eq_left i.isLt

private abbrev cf {m n : ℕ} (f : M m →ₗ[ℝ] M n) := TrivSqZeroExt.map f
private theorem aug_cf {m n : ℕ} (f : M m →ₗ[ℝ] M n) : (aug n).comp (cf f) = aug m := by
  ext w
  simp [aug]

private abbrev H {m n : ℕ} (f : M m →ₗ[ℝ] M n) : G m →* G n :=
  identityBodyCoefficientHom (d := 1) (aug m) (aug n) (cf f) (aug_cf f)
    (b m) (b n) (bound m) (bound n)
private abbrev L {m n : ℕ} (f : M m →ₗ[ℝ] M n) :=
  augmentationIdealCoefficientMap (aug m) (aug n) (cf f) (aug_cf f)
private abbrev T {m n : ℕ} (f : M m →ₗ[ℝ] M n) :=
  Algebra.TensorProduct.map (AlgHom.id ℝ S) (cf f)

private theorem translate_image {m n : ℕ} (f : M m →ₗ[ℝ] M n) (z : M m) :
    H f (translate z) = translate (f z) := by
  apply (O n).injective
  apply Multiplicative.toAdd.injective
  funext i
  apply Subtype.ext
  rw [identityBodyCoefficientHom_offset_val, translate_offset, translate_offset, τ,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  simp [τ]

private def killed : M 3 := Pi.single 2 1
private def missing : M 2 := Pi.single 1 1

-- A nonzero native shift is collapsed by the merge.
example : translate killed ≠ 1 ∧ H merge (translate killed) = 1 := by
  constructor
  · intro h
    have he := translate_offset killed 0
    rw [h, (O 3).map_one] at he
    change 0 = τ (TrivSqZeroExt.inr killed) at he
    have hz := congrArg (fun z : A 3 ↦ (S.tensorEval (W 3) two z).snd 2) he
    simp [τ, killed] at hz
  · rw [translate_image]
    have hz : merge killed = 0 := by ext i; simp [merge, killed]
    rw [hz]
    apply (O 2).injective
    apply Multiplicative.toAdd.injective
    funext i
    apply Subtype.ext
    rw [translate_offset, (O 2).map_one]
    change τ (TrivSqZeroExt.inr (0 : M 2)) = 0
    simp [τ]

-- Every transported offset has zero second coefficient, but this target shift has coefficient 1.
example : translate missing ∉ Set.range (H merge) := by
  rintro ⟨u, hu⟩
  have h := identityBodyCoefficientHom_offset_val (aug 3) (aug 2) (cf merge) (aug_cf merge)
    (b 3) (b 2) (bound 3) (bound 2) u 0
  change ((O 2 (H merge u)).toAdd 0).val = T merge ((O 3 u).toAdd 0).val at h
  rw [hu, translate_offset] at h
  have hx := congrArg (fun t : A 2 ↦ (S.tensorEval (W 2) two t).snd 1) h
  have hm (s : A 3) : S.tensorEval (W 2) two (T merge s) =
      cf merge (S.tensorEval (W 3) two s) :=
    AlgHom.congr_fun (S.tensorEval_comp_map_coeff (cf merge) two) s
  change (S.tensorEval (W 2) two (τ (TrivSqZeroExt.inr missing))).snd 1 = _ at hx
  rw [show (S.tensorEval (W 2) two (T merge ((O 3 u).toAdd 0).val)).snd 1 = 0 by
    rw [hm]
    simp [merge]] at hx
  simp [τ, missing] at hx

private theorem drop_surj_ideal : Function.Surjective (L drop) := by
  intro y
  refine ⟨ideal 3 (extend y.val.snd), Subtype.ext ?_⟩
  rw [augmentationIdealCoefficientMap_val]
  change cf drop (TrivSqZeroExt.inr (extend y.val.snd)) = y.val
  rw [TrivSqZeroExt.map_inr, retract]
  exact ((TrivSqZeroExt.mem_kerIdeal_iff_inr ℝ (M 2) y.val).mp y.property).symm

private theorem extend_inj_ideal : Function.Injective (L extend) := by
  intro x y h
  have hx := congrArg (fun z : I 3 ↦ drop z.val.snd) h
  simp only [augmentationIdealCoefficientMap_val, TrivSqZeroExt.snd_map, retract] at hx
  exact (ideal 2).symm.injective hx

example : Function.Surjective (H drop) :=
  (identityBodyCoefficientHom_surjective_iff (aug 3) (aug 2) (cf drop) (aug_cf drop)
    (b 3) (b 2) (bound 3) (bound 2) (0 : Fin 1)).2 drop_surj_ideal

example : Function.Injective (H extend) :=
  (identityBodyCoefficientHom_injective_iff (aug 2) (aug 3) (cf extend) (aug_cf extend)
    (b 2) (b 3) (bound 2) (bound 3) (0 : Fin 1)).2 extend_inj_ideal

-- A concrete lift of a shift with two nonzero components, computed without surjectivity.
private def source : M 3 := fun j ↦ if j = 0 then 4 else if j = 1 then 7 else 9
private def target : M 2 := fun j ↦ if j = 0 then 4 else 7

example : H drop (translate source) = translate target := by
  rw [translate_image]
  congr 1
  funext j
  fin_cases j <;> rfl

example : (S.tensorEval (W 2) two ((H drop (translate source)).val (X 2))).fst = 2 ∧
    (S.tensorEval (W 2) two ((H drop (translate source)).val (X 2))).snd 0 = 4 ∧
    (S.tensorEval (W 2) two ((H drop (translate source)).val (X 2))).snd 1 = 7 := by
  rw [translate_image, translate_X]
  norm_num [τ, X, two, increment, drop, source, Subalgebra.tensorEval_tmul]

end CartesianCoefficientHomLiftTest
