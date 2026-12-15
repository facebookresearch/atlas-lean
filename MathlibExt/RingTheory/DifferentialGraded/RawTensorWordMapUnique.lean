/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Author: @toskua
-/
module

public import MathlibExt.RingTheory.DifferentialGraded.RawTensorWordDerivationUnique

/-!
# Uniqueness of multiplicative raw tensor-word cochains

Two multiplicative cochains of degree zero on the tensor-word carrier
agree when they agree on the unit and generator. Their difference is a
relative derivation with the two original endpoint cochains. Tensor
additivity cancels the off-diagonal term, and all-word derivation
uniqueness applies without assuming that the cochains are closed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalCategory.TensorWord
open CochainComplex.HomComplex

namespace CochainComplex

universe u

variable {R : Type u} [CommRing R]
variable [∀ X Y : GradedObject ℤ (ModuleCat.{u} R), GradedObject.HasTensor X Y]

private theorem raw_tensor_diagonal_sub
    {P A : CochainComplex (ModuleCat.{u} R) ℤ} (F G : Cochain P A 0) :
    Cochain.tensor F F - Cochain.tensor G G =
      Cochain.tensor (F - G) F + Cochain.tensor G (F - G) := by
  have hL := Cochain.tensor_add_left (F - G) G F
  have hR := Cochain.tensor_add_right G (F - G) G
  rw [sub_add_cancel] at hL hR
  apply (sub_eq_iff_eq_add).2
  rw [hL, hR, add_assoc]

variable [∀ X : ModuleCat.{u} R,
  PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
    ((curriedTensor (ModuleCat.{u} R)).obj X)]
variable [∀ X : ModuleCat.{u} R,
  PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
    ((curriedTensor (ModuleCat.{u} R)).flip.obj X)]
variable [∀ W X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasTensor₄ObjExt W X Y Z]
variable [∀ X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasGoodTensorTensor₂₃ X Y Z]
variable [∀ X : CochainComplex (ModuleCat.{u} R) ℤ,
  PreservesColimitsOfShape (Discrete ℕ) (tensorLeft X)]
variable [∀ X : CochainComplex (ModuleCat.{u} R) ℤ,
  PreservesColimitsOfShape (Discrete ℕ) (tensorRight X)]

/-- The difference of two multiplicative raw degree-zero cochains
satisfies the actual relative Leibniz law with endpoints `(F,G)`. No
closedness or monoid-map structure on either raw cochain is assumed. -/
theorem rawTensorWordMap_sub_leibniz
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (F G : Cochain (tensorWordObj X) M.X 0)
    (hFmul : (Cochain.ofHom (tensorWordMul X)).comp F (zero_add 0) =
      (Cochain.tensor F F).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0))
    (hGmul : (Cochain.ofHom (tensorWordMul X)).comp G (zero_add 0) =
      (Cochain.tensor G G).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0)) :
    (Cochain.ofHom (tensorWordMul X)).comp (F - G) (zero_add 0) =
      (Cochain.tensor (F - G) F).comp
          (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0) +
        (Cochain.tensor G (F - G)).comp
          (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0) := by
  rw [Cochain.comp_sub, hFmul, hGmul, ← Cochain.sub_comp,
    raw_tensor_diagonal_sub, Cochain.add_comp]

/-- Multiplicative raw degree-zero cochains on the actual word carrier
are determined by the source unit and generator. The common unit value
need not be separately identified with the target monoid's unit. -/
theorem rawTensorWordMap_unique
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (F G : Cochain (tensorWordObj X) M.X 0)
    (hFmul : (Cochain.ofHom (tensorWordMul X)).comp F (zero_add 0) =
      (Cochain.tensor F F).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0))
    (hGmul : (Cochain.ofHom (tensorWordMul X)).comp G (zero_add 0) =
      (Cochain.tensor G G).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0))
    (hunit : (Cochain.ofHom (tensorWordOne X)).comp F (zero_add 0) =
      (Cochain.ofHom (tensorWordOne X)).comp G (zero_add 0))
    (hgen : (Cochain.ofHom (tensorWordGenerator X)).comp F (zero_add 0) =
      (Cochain.ofHom (tensorWordGenerator X)).comp G (zero_add 0)) : F = G := by
  apply sub_eq_zero.mp
  apply rawTensorWordDerivation_zero X M 0 F G (F - G)
    (rawTensorWordMap_sub_leibniz X M F G hFmul hGmul)
  · rw [Cochain.comp_sub, hunit, sub_self]
  · rw [Cochain.comp_sub, hgen, sub_self]

end CochainComplex
