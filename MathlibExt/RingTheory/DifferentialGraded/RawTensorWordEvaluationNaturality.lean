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

public import MathlibExt.RingTheory.DifferentialGraded.RawTensorWordEvaluation
public import MathlibExt.RingTheory.DifferentialGraded.RawTensorWordMapUnique

/-!
# Naturality of raw tensor-word evaluation

Postcomposition by a monoid morphism commutes with raw word evaluation.
The morphism's multiplication and unit laws give the equations needed
for all-word uniqueness. When the generator is a complex morphism,
raw evaluation agrees with the original native tensor-word lift.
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

/-- Actual target monoid maps commute with raw whole-word evaluation, for
every raw generator, including generators whose Hom differential is nonzero. -/
theorem rawTensorWordEvaluation_comp
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M N : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) (k : M ⟶ N)
    (σ : Cochain X M.X 0) :
    (rawTensorWordEvaluation X M σ).comp (Cochain.ofHom k.hom) (zero_add 0) =
      rawTensorWordEvaluation X N (σ.comp (Cochain.ofHom k.hom) (zero_add 0)) := by
  let F := rawTensorWordEvaluation X M σ
  let G := rawTensorWordEvaluation X N (σ.comp (Cochain.ofHom k.hom) (zero_add 0))
  have hkmul : MonObj.mul (X := M.X) ≫ k.hom =
      HomologicalComplex.tensorHom k.hom k.hom ≫ MonObj.mul (X := N.X) :=
    IsMonHom.mul_hom k.hom
  have hpost : (Cochain.ofHom (tensorWordMul X)).comp
        (F.comp (Cochain.ofHom k.hom) (zero_add 0)) (zero_add 0) =
      (Cochain.tensor
          (F.comp (Cochain.ofHom k.hom) (zero_add 0))
          (F.comp (Cochain.ofHom k.hom) (zero_add 0))).comp
        (Cochain.ofHom (MonObj.mul (X := N.X))) (zero_add 0) := by
    rw [← Cochain.comp_assoc_of_first_is_zero_cochain,
      rawTensorWordEvaluation_mul,
      Cochain.comp_assoc_of_second_is_zero_cochain, ← Cochain.ofHom_comp,
      hkmul, Cochain.ofHom_comp, ← Cochain.comp_assoc_of_third_is_zero_cochain,
      Cochain.tensor_comp_ofHom_tensorHom]
  apply rawTensorWordMap_unique X N
    (F.comp (Cochain.ofHom k.hom) (zero_add 0)) G hpost
    (rawTensorWordEvaluation_mul X N _)
  · rw [← Cochain.comp_assoc_of_first_is_zero_cochain,
      rawTensorWordEvaluation_unit, ← Cochain.ofHom_comp,
      IsMonHom.one_hom, rawTensorWordEvaluation_unit]
  · rw [← Cochain.comp_assoc_of_first_is_zero_cochain,
      rawTensorWordEvaluation_generator, rawTensorWordEvaluation_generator]

/-- On an actual generator complex map, the raw whole-word evaluation is
the native tensor-word lift. The zero-map case retains the actual empty unit. -/
theorem rawTensorWordEvaluation_ofHom
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) (g : X ⟶ M.X) :
    rawTensorWordEvaluation X M (Cochain.ofHom g) =
      Cochain.ofHom (tensorWordLift M g) := by
  let _ : ∀ T : CochainComplex (ModuleCat.{u} R) ℤ,
      PreservesColimitsOfShape (Discrete (Σ _ : ℕ, ℕ)) (tensorRight T) :=
    fun T => preservesColimitsOfShape_of_equiv
      (Discrete.equivalence ((Equiv.sigmaEquivProd ℕ ℕ).trans Nat.pairEquiv).symm)
      (tensorRight T)
  have hmul : (Cochain.ofHom (tensorWordMul X)).comp
        (Cochain.ofHom (tensorWordLift M g)) (zero_add 0) =
      (Cochain.tensor (Cochain.ofHom (tensorWordLift M g))
          (Cochain.ofHom (tensorWordLift M g))).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0) := by
    rw [Cochain.tensor_ofHom, ← Cochain.ofHom_comp, ← Cochain.ofHom_comp]
    exact congrArg Cochain.ofHom (IsMonHom.mul_hom (tensorWordLift M g))
  apply rawTensorWordMap_unique X M
    (rawTensorWordEvaluation X M (Cochain.ofHom g))
    (Cochain.ofHom (tensorWordLift M g)) (rawTensorWordEvaluation_mul X M _) hmul
  · have hone : tensorWordOne X ≫ tensorWordLift M g = MonObj.one (X := M.X) :=
      IsMonHom.one_hom (tensorWordLift M g)
    exact (rawTensorWordEvaluation_unit X M (Cochain.ofHom g)).trans
      ((congrArg Cochain.ofHom hone).symm.trans
        (Cochain.ofHom_comp (tensorWordOne X) (tensorWordLift M g)))
  · rw [rawTensorWordEvaluation_generator, ← Cochain.ofHom_comp, tensorWordLift_beta]

end CochainComplex
