/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianAugmentationVectorFieldFamilies
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Coefficient maps on Cartesian augmentation vector-field families

An augmentation-preserving algebra map restricts to a linear map on the actual augmentation
ideals. Applying the native tensor algebra map to the offsets of a Cartesian identity-body
automorphism transforms the field family by the matrix of this restricted map. The ordinary
coordinate tensors are unchanged; the target automorphism is constructed from the mapped
offsets by the existing target offset equivalence.
-/

public section

noncomputable section

open scoped ContDiff TensorProduct
open ContDiffTaylor

namespace SyntheticDifferentialGeometry.Cahiers

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "S(" d ")" => smoothFunctions E(d)
local notation "F(" d ", " W ")" => S(d) ⊗[ℝ] W

variable {W V ι κ : Type*} [CommRing W] [Algebra ℝ W] [CommRing V] [Algebra ℝ V]
variable {d : ℕ} (α : W →ₐ[ℝ] ℝ) (β : V →ₐ[ℝ] ℝ) (η : W →ₐ[ℝ] V)
variable (hη : β.comp η = α)

local notation "I" => RingHom.ker (AlgHom.toRingHom α)
local notation "J" => RingHom.ker (AlgHom.toRingHom β)
local notation "K" => RingHom.ker (AlgHom.toRingHom (familyAugmentation α d))
local notation "L" => RingHom.ker (AlgHom.toRingHom (familyAugmentation β d))
local notation "M" => Algebra.TensorProduct.map (AlgHom.id ℝ S(d)) η

private local instance (A : Type*) [CommRing A] [Algebra ℝ A] (n : ℕ) :
    CommRing F(n, A) := Algebra.TensorProduct.instCommRing (R := ℝ) (A := ↥S(n)) (B := A)

/-- The literal restriction of an augmentation-preserving coefficient map to the actual
coefficient ideals. -/
@[expose]
def augmentationIdealCoefficientMap : I →ₗ[ℝ] J :=
  η.toLinearMap.restrict (p := (I).restrictScalars ℝ) (q := (J).restrictScalars ℝ) fun w hw ↦ by
    change β (η w) = 0
    exact (AlgHom.congr_fun hη w).trans hw

/-- The included image of an ideal element is its actual coefficient-algebra image. -/
@[simp]
theorem augmentationIdealCoefficientMap_val (w : I) :
    (augmentationIdealCoefficientMap α β η hη w).val = η w.val := rfl

private theorem eval_coefficientMap (z : F(d, W)) (x : E(d)) :
    S(d).tensorEval V x (M z) = η (S(d).tensorEval W x z) :=
  AlgHom.congr_fun (S(d).tensorEval_comp_map_coeff η x) z

/-- The native tensor coefficient map restricted to the actual Cartesian augmentation ideals. -/
@[expose]
def tensorAugmentationIdealCoefficientMap : K →ₗ[ℝ] L :=
  (M).toLinearMap.restrict (p := (K).restrictScalars ℝ) (q := (L).restrictScalars ℝ) fun z hz ↦ by
    change familyAugmentation β d (M z) = 0
    apply Subtype.ext
    funext x
    rw [familyAugmentation_apply, eval_coefficientMap η]
    have ha (w : W) : β (η w) = α w := AlgHom.congr_fun hη w
    rw [ha, ← familyAugmentation_apply]
    change familyAugmentation α d z = 0 at hz
    rw [hz]

/-- The included image of an offset is the native tensor coefficient map on that offset. -/
@[simp]
theorem tensorAugmentationIdealCoefficientMap_val (z : K) :
    (tensorAugmentationIdealCoefficientMap α β η hη z).val = M z.val := rfl

variable (basis : Module.Basis ι ℝ (RingHom.ker α.toRingHom))
variable (basis' : Module.Basis κ ℝ (RingHom.ker β.toRingHom))
variable (hα : RingHom.ker α.toRingHom ^ (1 + 1) = ⊥)
variable (hβ : RingHom.ker β.toRingHom ^ (1 + 1) = ⊥)

local notation "O" => identityBodyAutOffsetEquiv (d := d) α (augmentationUnitBasis α basis) hα
local notation "P" => identityBodyAutOffsetEquiv (d := d) β (augmentationUnitBasis β basis') hβ

section Coordinate

variable [Finite ι] [Finite κ]

/-- Reconstructing with the coefficientwise images of the native offsets sends each ordinary
coordinate to the coefficient image of its original image. In particular the untwisted smooth
coordinate tensor, the scalar-unit part of the coordinate formula, is fixed by coefficient change.
-/
theorem coefficientMapOffsets_coordinate (u : identityBodyAut α d) (i : Fin d) :
    let t := fun j ↦ tensorAugmentationIdealCoefficientMap (d := d) α β η hη ((O u).toAdd j)
    let v := (P).symm (Multiplicative.ofAdd t)
    v.val (increment (0 : E(d)) i ⊗ₜ[ℝ] (1 : V)) =
      M (u.val (increment (0 : E(d)) i ⊗ₜ[ℝ] (1 : W))) := by
  dsimp only
  let t : Fin d → L := fun j ↦ tensorAugmentationIdealCoefficientMap α β η hη ((O u).toAdd j)
  let v := (P).symm (Multiplicative.ofAdd t)
  let x := increment (0 : E(d)) i
  change v.val (x ⊗ₜ[ℝ] (1 : V)) = M (u.val (x ⊗ₜ[ℝ] (1 : W)))
  have hv := identityBodyAutOffsetEquiv_apply_val β (augmentationUnitBasis β basis') hβ v i
  change ((P v).toAdd i).val = v.val (x ⊗ₜ[ℝ] (1 : V)) - (x ⊗ₜ[ℝ] (1 : V)) at hv
  rw [show P v = Multiplicative.ofAdd t from (P).apply_symm_apply _] at hv
  change M ((O u).toAdd i).val = _ at hv
  rw [identityBodyAutOffsetEquiv_apply_val, map_sub, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, map_one] at hv
  change M (u.val (x ⊗ₜ[ℝ] (1 : W))) - (x ⊗ₜ[ℝ] (1 : V)) =
    v.val (x ⊗ₜ[ℝ] (1 : V)) - (x ⊗ₜ[ℝ] (1 : V)) at hv
  simpa only [sub_add_cancel] using
    congrArg (fun z : F(d, V) ↦ z + (x ⊗ₜ[ℝ] (1 : V))) hv.symm

end Coordinate

variable [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- For the target automorphism reconstructed from the mapped native offsets, the `j`th
vector-field component is the `j`th row of the actual coefficient-ideal matrix applied to
the source field components. The two bases and their finite index types may differ. -/
theorem identityBodyVectorFieldFamilyEquiv_coefficientMapOffsets
    (u : identityBodyAut α d) (j : κ) (x : E(d)) (i : Fin d) :
    let t := fun k ↦ tensorAugmentationIdealCoefficientMap (d := d) α β η hη ((O u).toAdd k)
    let v := (P).symm (Multiplicative.ofAdd t)
    (identityBodyVectorFieldFamilyEquiv β basis' hβ v).toAdd j x i =
      ∑ a, LinearMap.toMatrix basis basis' (augmentationIdealCoefficientMap α β η hη) j a *
        (identityBodyVectorFieldFamilyEquiv α basis hα u).toAdd a x i := by
  dsimp only
  simp only [identityBodyVectorFieldFamilyEquiv_apply, MulEquiv.apply_symm_apply]
  let z : K := (O u).toAdd i
  let z' : L := tensorAugmentationIdealCoefficientMap α β η hη z
  let w : I := ⟨S(d).tensorEval W x z.val, tensorAugmentationIdeal_eval_mem α z x⟩
  let w' : J := ⟨S(d).tensorEval V x z'.val, tensorAugmentationIdeal_eval_mem β z' x⟩
  let f := augmentationIdealCoefficientMap α β η hη
  change basis'.repr w' j = ∑ a, LinearMap.toMatrix basis basis' f j a * basis.repr w a
  have h : w' = f w := Subtype.ext (eval_coefficientMap η z.val x)
  rw [h]
  exact (congrFun (LinearMap.toMatrix_mulVec_repr basis basis' f w) j).symm

end SyntheticDifferentialGeometry.Cahiers
