/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.TensorMonoidal

/-!
# Zero-operator coefficients for mixed tensor products

The zero-operator functor is compatible with the native tensor product.
A coefficient object in degree zero tensors with the original B operator
on the other factor, with no flatness or exactness assumption.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Category CategoryTheory.Preadditive HomologicalComplex

namespace MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [HasZeroObject C] [(curriedTensor C).Additive]
  [∀ X : C, ((curriedTensor C).obj X).Additive]

/-- Tensoring two zero operators gives the actual zero mixed operator. -/
theorem tensorObj_zeroB_B (K L : ChainComplex C ℕ) [HomologicalComplex.HasTensor K L] (n : ℕ) :
    (tensorObj (zeroB K) (zeroB L)).B n = 0 := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp only [tensorObj_B_ι, zeroB_B, zero_whiskerRight, whiskerLeft_zero,
    zero_comp, comp_zero, smul_zero, add_zero]

/-- The canonical tensor comparison for zero-operator native complexes. -/
def zeroBTensorIso (K L : ChainComplex C ℕ) [HomologicalComplex.HasTensor K L] :
    tensorObj (zeroB K) (zeroB L) ≅ zeroB (HomologicalComplex.tensorObj K L) :=
  isoOfUnderlying (Iso.refl _) (fun n => by simp [tensorObj_zeroB_B])

@[simp] theorem zeroBTensorIso_hom_underlying (K L : ChainComplex C ℕ)
    [HomologicalComplex.HasTensor K L] : (zeroBTensorIso K L).hom.underlying = 𝟙 _ := rfl

@[simp] theorem zeroBTensorIso_inv_underlying (K L : ChainComplex C ℕ)
    [HomologicalComplex.HasTensor K L] : (zeroBTensorIso K L).inv.underlying = 𝟙 _ := rfl

/-- Put an arbitrary coefficient object in degree zero with zero B. -/
def coefficientFunctor : C ⥤ MixedComplex C :=
  HomologicalComplex.single C (ComplexShape.down ℕ) 0 ⋙ zeroBFunctor

@[simp] theorem coefficientFunctor_underlying :
    coefficientFunctor (C := C) ⋙ underlyingFunctor C =
      HomologicalComplex.single C (ComplexShape.down ℕ) 0 := rfl

@[simp] theorem coefficientFunctor_B (A : C) (n : ℕ) :
    ((coefficientFunctor (C := C)).obj A).B n = 0 := rfl

/-- The monoidal unit is the ordinary coefficient unit in degree zero. -/
theorem coefficientFunctor_unit :
    (coefficientFunctor (C := C)).obj (𝟙_ C) = tensorUnit := rfl

section CoefficientSummands

variable (A : C) (M : MixedComplex C)
  [HomologicalComplex.HasTensor ((coefficientFunctor (C := C)).obj A).underlying M.underlying]
  [HomologicalComplex.HasTensor M.underlying ((coefficientFunctor (C := C)).obj A).underlying]

/-- The original left coefficient summand, with its canonical single-object map. -/
def coefficientLeftι (n : ℕ) :
    A ⊗ M.underlying.X n ⟶ (tensorObj ((coefficientFunctor (C := C)).obj A) M).underlying.X n :=
  ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 A).inv ▷ M.underlying.X n) ≫
    HomologicalComplex.ιTensorObj ((coefficientFunctor (C := C)).obj A).underlying M.underlying
      0 n n (zero_add n)

/-- The original right coefficient summand. -/
def coefficientRightι (n : ℕ) :
    M.underlying.X n ⊗ A ⟶ (tensorObj M ((coefficientFunctor (C := C)).obj A)).underlying.X n :=
  (M.underlying.X n ◁ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 A).inv) ≫
    HomologicalComplex.ιTensorObj M.underlying ((coefficientFunctor (C := C)).obj A).underlying
      n 0 n (add_zero n)

/-- Left degree-zero coefficients leave the original B operator on the
second factor, with positive sign. -/
@[reassoc]
theorem coefficientLeftι_B (n : ℕ) :
    coefficientLeftι A M n ≫ (tensorObj ((coefficientFunctor (C := C)).obj A) M).B n =
      (A ◁ M.B n) ≫ coefficientLeftι A M (n + 1) := by
  simp only [coefficientLeftι, assoc, tensorObj_B_ι, coefficientFunctor_B,
    zero_whiskerRight, zero_comp, comp_zero, zero_add, tensorSign_zero, one_smul]
  rw [whisker_exchange_assoc]

/-- Right degree-zero coefficients retain the first factor's original B. -/
@[reassoc]
theorem coefficientRightι_B (n : ℕ) :
    coefficientRightι A M n ≫ (tensorObj M ((coefficientFunctor (C := C)).obj A)).B n =
      (M.B n ▷ A) ≫ coefficientRightι A M (n + 1) := by
  simp only [coefficientRightι, assoc, tensorObj_B_ι, coefficientFunctor_B,
    whiskerLeft_zero, zero_comp, comp_zero, smul_zero, add_zero]
  rw [← whisker_exchange_assoc]

end CoefficientSummands

section MonoidalZeroOperator

variable [∀ X Y : GradedObject ℕ C, GradedObject.HasTensor X Y]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
  [∀ X Y Z W : GradedObject ℕ C, GradedObject.HasTensor₄ObjExt X Y Z W]
  [∀ X Y Z : GradedObject ℕ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℕ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]

/-- The canonical zero-operator functor is strong monoidal with the
identity underlying tensor comparison. -/
def zeroBFunctorMonoidal : (zeroBFunctor (C := C)).CoreMonoidal where
  εIso := Iso.refl _
  μIso K L := zeroBTensorIso K L
  μIso_hom_natural_left f L := by
    apply (underlyingFunctor C).map_injective
    simp
  μIso_hom_natural_right K f := by
    apply (underlyingFunctor C).map_injective
    simp
  associativity K L P := by
    apply (underlyingFunctor C).map_injective
    simp
  left_unitality K := by
    apply (underlyingFunctor C).map_injective
    simp
  right_unitality K := by
    apply (underlyingFunctor C).map_injective
    simp

noncomputable instance instZeroBFunctorMonoidal : (zeroBFunctor (C := C)).Monoidal :=
  (zeroBFunctorMonoidal (C := C)).toMonoidal

end MonoidalZeroOperator

end MixedComplex
