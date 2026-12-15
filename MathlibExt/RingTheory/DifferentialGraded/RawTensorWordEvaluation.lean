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

public import MathlibExt.Algebra.Homology.HomotopyCategory.RawCochainCoproduct
public import MathlibExt.Algebra.Homology.TensorCochainCoherence
public import MathlibExt.CategoryTheory.Monoidal.TensorWord
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Evaluation of tensor words by raw cochains

A homogeneous cochain of degree zero into a monoid of cochain complexes
evaluates each finite tensor word. The coproduct evaluation preserves the
word unit and concatenation. Its internal Hom differential is computed
from the differential of the generator, without a closedness assumption.
The tensor calculation permits independent source and target factors.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalCategory.TensorWord

namespace CochainComplex

universe u

open HomComplex

variable {R : Type u} [CommRing R]

private theorem raw_tensor_rectangular_δ_v
    {P Q A B : CochainComplex (ModuleCat.{u} R) ℤ}
    [GradedObject.HasTensor P.X Q.X] [GradedObject.HasTensor A.X B.X]
    (F : Cochain P A 0) (G : Cochain Q B 0) (p q : ℤ) (hpq : p + 1 = q) :
    (HomComplex.δ 0 1 (Cochain.tensor F G)).v p q hpq =
      (Cochain.tensor (HomComplex.δ 0 1 F) G).v p q (by omega) +
        (Cochain.tensor F (HomComplex.δ 0 1 G)).v p q (by omega) := by
  have h := Cochain.tensor_δ_v (m := 0) (n := 0) F G p q (by omega)
  change (δ 0 1 (Cochain.tensor F G)).v p q hpq =
    (Cochain.tensor (δ 0 1 F) G).v p q (by omega) +
      (0 : ℤ).negOnePow •
        (Cochain.tensor F (δ 0 1 G)).v p q (by omega) at h
  simpa only [Int.negOnePow_zero, one_smul] using h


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

omit [∀ W X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ X : ModuleCat.{u} R,
    PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
      ((curriedTensor (ModuleCat.{u} R)).obj X)] in
private theorem raw_leftUnitor_hom (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (λ_ K).hom = (HomologicalComplex.leftUnitor K).hom := rfl

omit [∀ W X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ X : ModuleCat.{u} R,
    PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
      ((curriedTensor (ModuleCat.{u} R)).obj X)] in
private theorem raw_leftUnitor_inv (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (λ_ K).inv = (HomologicalComplex.leftUnitor K).inv := rfl

omit [∀ W X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ X : ModuleCat.{u} R,
    PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
      ((curriedTensor (ModuleCat.{u} R)).obj X)] in
private theorem raw_rightUnitor_hom (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (ρ_ K).hom = (HomologicalComplex.rightUnitor K).hom := rfl

omit [∀ W X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ X : ModuleCat.{u} R,
    PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
      ((curriedTensor (ModuleCat.{u} R)).obj X)] in
private theorem raw_rightUnitor_inv (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (ρ_ K).inv = (HomologicalComplex.rightUnitor K).inv := rfl

omit [∀ W X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ X : ModuleCat.{u} R,
    PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
      ((curriedTensor (ModuleCat.{u} R)).obj X)] in
private theorem raw_associator_hom
    (K L N : CochainComplex (ModuleCat.{u} R) ℤ) :
    (α_ K L N).hom = (HomologicalComplex.associator K L N).hom := rfl

private theorem raw_one_mul
    {P : CochainComplex (ModuleCat.{u} R) ℤ}
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (α : Cochain P M.X 0) :
    (Cochain.tensor (Cochain.ofHom (MonObj.one (X := M.X))) α).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0) =
      (Cochain.ofHom (λ_ P).hom).comp α (zero_add 0) := by
  have hfactor :
      Cochain.tensor (Cochain.ofHom (MonObj.one (X := M.X))) α =
        (Cochain.tensor
          (Cochain.ofHom (𝟙 (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)))) α).comp
          (Cochain.ofHom (HomologicalComplex.tensorHom
            (MonObj.one (X := M.X)) (𝟙 M.X))) (zero_add 0) := by
    simpa only [Cochain.id_comp, Cochain.comp_id] using
      (Cochain.tensor_comp_ofHom_tensorHom
        (Cochain.ofHom (𝟙 (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)))) α
        (MonObj.one (X := M.X)) (𝟙 M.X)).symm
  have hmul : HomologicalComplex.tensorHom
      (MonObj.one (X := M.X)) (𝟙 M.X) ≫ MonObj.mul (X := M.X) =
        (λ_ M.X).hom := MonObj.one_mul M.X
  rw [hfactor, Cochain.comp_assoc_of_third_is_zero_cochain,
    ← Cochain.ofHom_comp, hmul]
  have hTensorUnit :
      (Cochain.tensor (Cochain.ofHom
          (𝟙 (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ)))) α :
        Cochain (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⊗ P)
          (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⊗ M.X) 0) =
      Cochain.tensor
        (Cochain.ofHom (𝟙 (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)))) α := rfl
  have hu :
      ((Cochain.ofHom (λ_ P).inv).comp
        (Cochain.tensor
          (Cochain.ofHom (𝟙 (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)))) α)
        (zero_add 0)).comp (Cochain.ofHom (λ_ M.X).hom) (zero_add 0) = α := by
    have hNative :
        ((Cochain.ofHom (λ_ P).inv).comp
          (Cochain.tensor (Cochain.ofHom
            (𝟙 (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ)))) α)
          (zero_add 0)).comp (Cochain.ofHom (λ_ M.X).hom) (zero_add 0) = α := by
      simpa only [← raw_leftUnitor_inv, ← raw_leftUnitor_hom] using
        Cochain.leftUnitor_inv_comp_tensor_ofHom_id_comp_leftUnitor α
    exact (congrArg (fun z : Cochain (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⊗ P)
        (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⊗ M.X) 0 =>
      ((Cochain.ofHom (λ_ P).inv).comp z (zero_add 0)).comp
        (Cochain.ofHom (λ_ M.X).hom) (zero_add 0)) hTensorUnit.symm).trans hNative
  have hh := congrArg (fun z : Cochain P M.X 0 =>
    (Cochain.ofHom (λ_ P).hom).comp z (zero_add 0)) hu
  simpa only [← Cochain.comp_assoc_of_first_is_zero_cochain,
    ← Cochain.ofHom_comp, Iso.hom_inv_id, Cochain.id_comp] using hh

private theorem raw_mul_one
    {P : CochainComplex (ModuleCat.{u} R) ℤ}
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (α : Cochain P M.X 0) :
    (Cochain.tensor α (Cochain.ofHom (MonObj.one (X := M.X)))).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0) =
      (Cochain.ofHom (ρ_ P).hom).comp α (zero_add 0) := by
  have hfactor :
      Cochain.tensor α (Cochain.ofHom (MonObj.one (X := M.X))) =
        (Cochain.tensor α
          (Cochain.ofHom (𝟙 (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))))).comp
          (Cochain.ofHom (HomologicalComplex.tensorHom
            (𝟙 M.X) (MonObj.one (X := M.X)))) (zero_add 0) := by
    simpa only [Cochain.id_comp, Cochain.comp_id] using
      (Cochain.tensor_comp_ofHom_tensorHom α
        (Cochain.ofHom (𝟙 (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))))
        (𝟙 M.X) (MonObj.one (X := M.X))).symm
  have hmul : HomologicalComplex.tensorHom
      (𝟙 M.X) (MonObj.one (X := M.X)) ≫ MonObj.mul (X := M.X) =
        (ρ_ M.X).hom := MonObj.mul_one M.X
  rw [hfactor, Cochain.comp_assoc_of_third_is_zero_cochain,
    ← Cochain.ofHom_comp, hmul]
  have hTensorUnit :
      (Cochain.tensor α (Cochain.ofHom
          (𝟙 (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ)))) :
        Cochain (P ⊗ 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))
          (M.X ⊗ 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)) 0) =
      Cochain.tensor α
        (Cochain.ofHom (𝟙 (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)))) := rfl
  have hu :
      ((Cochain.ofHom (ρ_ P).inv).comp
        (Cochain.tensor α
          (Cochain.ofHom (𝟙 (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)))))
        (zero_add 0)).comp (Cochain.ofHom (ρ_ M.X).hom) (zero_add 0) = α := by
    have hNative :
        ((Cochain.ofHom (ρ_ P).inv).comp
          (Cochain.tensor α (Cochain.ofHom
            (𝟙 (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ)))))
          (zero_add 0)).comp (Cochain.ofHom (ρ_ M.X).hom) (zero_add 0) = α := by
      simpa only [← raw_rightUnitor_inv, ← raw_rightUnitor_hom] using
        Cochain.rightUnitor_inv_comp_tensor_ofHom_id_comp_rightUnitor α
    exact (congrArg (fun z : Cochain (P ⊗ 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))
        (M.X ⊗ 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)) 0 =>
      ((Cochain.ofHom (ρ_ P).inv).comp z (zero_add 0)).comp
        (Cochain.ofHom (ρ_ M.X).hom) (zero_add 0)) hTensorUnit.symm).trans hNative
  have hh := congrArg (fun z : Cochain P M.X 0 =>
    (Cochain.ofHom (ρ_ P).hom).comp z (zero_add 0)) hu
  simpa only [← Cochain.comp_assoc_of_first_is_zero_cochain,
    ← Cochain.ofHom_comp, Iso.hom_inv_id, Cochain.id_comp] using hh

private theorem raw_mul_assoc
    {P Q T : CochainComplex (ModuleCat.{u} R) ℤ}
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (α : Cochain P M.X 0) (β : Cochain Q M.X 0) (γ : Cochain T M.X 0) :
    (Cochain.tensor
        ((Cochain.tensor α β).comp
          (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0)) γ).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0) =
      (Cochain.ofHom (α_ P Q T).hom).comp
        ((Cochain.tensor α
          ((Cochain.tensor β γ).comp
            (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0))).comp
          (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0))
        (zero_add 0) := by
  have hleft : Cochain.tensor
      ((Cochain.tensor α β).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0)) γ =
      (Cochain.tensor (Cochain.tensor α β) γ).comp
        (Cochain.ofHom (HomologicalComplex.tensorHom
          (MonObj.mul (X := M.X)) (𝟙 M.X))) (zero_add 0) := by
    simpa only [Cochain.comp_id] using
      (Cochain.tensor_comp_ofHom_tensorHom (Cochain.tensor α β) γ
        (MonObj.mul (X := M.X)) (𝟙 M.X)).symm
  have hright : Cochain.tensor α
      ((Cochain.tensor β γ).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0)) =
      (Cochain.tensor α (Cochain.tensor β γ)).comp
        (Cochain.ofHom (HomologicalComplex.tensorHom
          (𝟙 M.X) (MonObj.mul (X := M.X)))) (zero_add 0) := by
    simpa only [Cochain.comp_id] using
      (Cochain.tensor_comp_ofHom_tensorHom α (Cochain.tensor β γ)
        (𝟙 M.X) (MonObj.mul (X := M.X))).symm
  have hmul : HomologicalComplex.tensorHom
      (MonObj.mul (X := M.X)) (𝟙 M.X) ≫ MonObj.mul (X := M.X) =
      (α_ M.X M.X M.X).hom ≫
        HomologicalComplex.tensorHom (𝟙 M.X) (MonObj.mul (X := M.X)) ≫
        MonObj.mul (X := M.X) := MonObj.mul_assoc M.X
  have hassoc : (Cochain.tensor (Cochain.tensor α β) γ).comp
        (Cochain.ofHom (α_ M.X M.X M.X).hom) (zero_add 0) =
      (Cochain.ofHom (α_ P Q T).hom).comp
        (Cochain.tensor α (Cochain.tensor β γ)) (zero_add 0) := by
    simpa only [← raw_associator_hom] using Cochain.tensor_assoc α β γ
  have hfinish : (Cochain.tensor α (Cochain.tensor β γ)).comp
        ((Cochain.ofHom (HomologicalComplex.tensorHom
          (𝟙 M.X) (MonObj.mul (X := M.X)))).comp
          (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0)) (zero_add 0) =
      (Cochain.tensor α ((Cochain.tensor β γ).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0))).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0) := by
    rw [← Cochain.comp_assoc_of_third_is_zero_cochain, ← hright]
  rw [hleft, Cochain.comp_assoc_of_third_is_zero_cochain,
    ← Cochain.ofHom_comp, hmul, Cochain.ofHom_comp, Cochain.ofHom_comp,
    ← Cochain.comp_assoc_of_third_is_zero_cochain,
    ← Cochain.comp_assoc_of_third_is_zero_cochain, hassoc,
    Cochain.comp_assoc_of_first_is_zero_cochain,
    Cochain.comp_assoc_of_first_is_zero_cochain, hfinish]

/-- Evaluate the unit separately and multiply every nonempty finite word.
The generator is a raw cochain, not an assumed complex morphism. -/
noncomputable def rawTensorWordEval
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (σ : HomComplex.Cochain X M.X 0) :
    ∀ n : ℕ, HomComplex.Cochain
      (CategoryTheory.MonoidalCategory.TensorPower.tensorPowObj X n) M.X 0
  | 0 => HomComplex.Cochain.ofHom (MonObj.one (X := M.X))
  | 1 => (HomComplex.Cochain.ofHom (λ_ X).hom).comp σ (zero_add 0)
  | n + 2 => (HomComplex.Cochain.tensor (rawTensorWordEval X M σ (n + 1)) σ).comp
      (HomComplex.Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0)

/-- The empty word evaluates to the actual monoid unit. -/
theorem rawTensorWordEval_zero
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (σ : HomComplex.Cochain X M.X 0) :
    rawTensorWordEval X M σ 0 =
      HomComplex.Cochain.ofHom (MonObj.one (X := M.X)) := rfl

/-- The length-one value includes the literal left unitor. -/
theorem rawTensorWordEval_one
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (σ : HomComplex.Cochain X M.X 0) :
    rawTensorWordEval X M σ 1 =
      (HomComplex.Cochain.ofHom (λ_ X).hom).comp σ (zero_add 0) := rfl

/-- Every subsequent value is the real target multiplication. -/
theorem rawTensorWordEval_succ
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (σ : HomComplex.Cochain X M.X 0) (n : ℕ) :
    rawTensorWordEval X M σ (n + 2) =
      (HomComplex.Cochain.tensor (rawTensorWordEval X M σ (n + 1)) σ).comp
        (HomComplex.Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0) := rfl

/-- The unit law makes the same raw multiplication recursion valid at
every successor, including the first nonempty word. -/
theorem rawTensorWordEval_step
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (σ : Cochain X M.X 0) (n : ℕ) :
    rawTensorWordEval X M σ (n + 1) =
      (Cochain.tensor (rawTensorWordEval X M σ n) σ).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0) := by
  cases n with
  | zero =>
      rw [rawTensorWordEval_one, rawTensorWordEval_zero]
      exact (raw_one_mul M σ).symm
  | succ n => exact rawTensorWordEval_succ X M σ n

/-- Evaluate both blocks and multiply: the resulting value is the
evaluation of their concatenation through the actual power-add isomorphism.
The generator remains an arbitrary raw cochain. -/
theorem rawTensorWordEval_add
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (σ : Cochain X M.X 0) (m n : ℕ) :
    rawTensorWordEval X M σ (m + n) =
      (Cochain.ofHom
        (CategoryTheory.MonoidalCategory.TensorPower.tensorPowAddIso X m n).hom).comp
        ((Cochain.tensor (rawTensorWordEval X M σ m)
            (rawTensorWordEval X M σ n)).comp
          (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0))
        (zero_add 0) := by
  induction n with
  | zero =>
      change rawTensorWordEval X M σ m =
        (Cochain.ofHom
          (ρ_ (CategoryTheory.MonoidalCategory.TensorPower.tensorPowObj X m)).inv).comp
          ((Cochain.tensor (rawTensorWordEval X M σ m)
              (Cochain.ofHom (MonObj.one (X := M.X)))).comp
            (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0)) (zero_add 0)
      rw [raw_mul_one M (rawTensorWordEval X M σ m),
        ← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp,
        Iso.inv_hom_id, Cochain.id_comp]
  | succ n ih =>
      have hpre : Cochain.tensor
          ((Cochain.ofHom
            (CategoryTheory.MonoidalCategory.TensorPower.tensorPowAddIso X m n).hom).comp
            ((Cochain.tensor (rawTensorWordEval X M σ m)
              (rawTensorWordEval X M σ n)).comp
                (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0))
            (zero_add 0)) σ =
          (Cochain.ofHom (HomologicalComplex.tensorHom
            (CategoryTheory.MonoidalCategory.TensorPower.tensorPowAddIso X m n).hom
            (𝟙 X))).comp
            (Cochain.tensor
              ((Cochain.tensor (rawTensorWordEval X M σ m)
                (rawTensorWordEval X M σ n)).comp
                  (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0)) σ)
            (zero_add 0) := by
        simpa only [Cochain.id_comp] using
          (Cochain.ofHom_tensorHom_comp_tensor
            (CategoryTheory.MonoidalCategory.TensorPower.tensorPowAddIso X m n).hom
            (𝟙 X)
            ((Cochain.tensor (rawTensorWordEval X M σ m)
              (rawTensorWordEval X M σ n)).comp
                (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0)) σ).symm
      change rawTensorWordEval X M σ ((m + n) + 1) = _
      rw [rawTensorWordEval_step, ih, hpre,
        Cochain.comp_assoc_of_first_is_zero_cochain, raw_mul_assoc,
        ← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp,
        ← rawTensorWordEval_step]
      rfl

/-- A zero generator kills every nonempty word; it does not kill the unit. -/
theorem rawTensorWordEval_zero_positive
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) (n : ℕ) :
    rawTensorWordEval X M 0 (n + 1) = 0 := by
  cases n with
  | zero =>
      rw [rawTensorWordEval_one, HomComplex.Cochain.comp_zero]
  | succ n =>
      rw [rawTensorWordEval_succ, HomComplex.Cochain.tensor_zero_right,
        HomComplex.Cochain.zero_comp]

/-- Componentwise descent evaluates every word length in the actual
tensor-word carrier. It has no chain-map or monoid-map field. -/
noncomputable def rawTensorWordEvaluation
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (σ : HomComplex.Cochain X M.X 0) :
    HomComplex.Cochain (tensorWordObj X) M.X 0 :=
  HomComplex.Cochain.coproductDesc
    (fun n : ℕ => CategoryTheory.MonoidalCategory.TensorPower.tensorPowObj X n)
    0 (rawTensorWordEval X M σ)

/-- The complete raw evaluation has the specified value on every
literal tensor-word summand. -/
theorem rawTensorWordEvaluation_ι
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (σ : HomComplex.Cochain X M.X 0) (n : ℕ) :
    (HomComplex.Cochain.ofHom (tensorWordι X n)).comp
      (rawTensorWordEvaluation X M σ) (zero_add 0) =
        rawTensorWordEval X M σ n := by
  exact HomComplex.Cochain.coproductDesc_ι _ 0 _ n

/-- The actual length-one generator recovers the arbitrary raw
degree-zero generator cochain. -/
theorem rawTensorWordEvaluation_generator
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (σ : HomComplex.Cochain X M.X 0) :
    (HomComplex.Cochain.ofHom (tensorWordGenerator X)).comp
      (rawTensorWordEvaluation X M σ) (zero_add 0) = σ := by
  let j : (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⊗ X) ⟶ tensorWordObj X :=
    tensorWordι X 1
  have hι : (Cochain.ofHom j).comp (rawTensorWordEvaluation X M σ) (zero_add 0) =
      (Cochain.ofHom (λ_ X).hom).comp σ (zero_add 0) :=
    (rawTensorWordEvaluation_ι X M σ 1).trans (rawTensorWordEval_one X M σ)
  change (Cochain.ofHom ((λ_ X).inv ≫ j)).comp
    (rawTensorWordEvaluation X M σ) (zero_add 0) = σ
  rw [HomComplex.Cochain.ofHom_comp,
    HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain, hι,
    ← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
    ← HomComplex.Cochain.ofHom_comp, Iso.inv_hom_id,
    HomComplex.Cochain.id_comp]

/-- The empty-word differential is zero because the unit is an actual
complex morphism. -/
theorem rawTensorWordEval_zero_δ
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (σ : HomComplex.Cochain X M.X 0) :
    HomComplex.δ 0 1 (rawTensorWordEval X M σ 0) = 0 := by
  exact HomComplex.δ_ofHom _

/-- Length one retains the entire differential of the raw generator. -/
theorem rawTensorWordEval_one_δ
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (σ : HomComplex.Cochain X M.X 0) :
    HomComplex.δ 0 1 (rawTensorWordEval X M σ 1) =
      (HomComplex.Cochain.ofHom (λ_ X).hom).comp
        (HomComplex.δ 0 1 σ) (zero_add 1) := by
  exact HomComplex.δ_ofHom_comp _ σ 1

/-- Differentiate every nonempty word by the real cochain tensor
Leibniz rule. The two tensor terms retain their internal Koszul signs. -/
theorem rawTensorWordEval_succ_δ
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (σ : HomComplex.Cochain X M.X 0) (n : ℕ) :
    let L : Cochain
        (HomologicalComplex.tensorObj
          (CategoryTheory.MonoidalCategory.TensorPower.tensorPowObj X (n + 1)) X)
        (HomologicalComplex.tensorObj M.X M.X) 1 :=
      Cochain.tensor (HomComplex.δ 0 1 (rawTensorWordEval X M σ (n + 1))) σ
    let K : Cochain
        (HomologicalComplex.tensorObj
          (CategoryTheory.MonoidalCategory.TensorPower.tensorPowObj X (n + 1)) X)
        (HomologicalComplex.tensorObj M.X M.X) 1 :=
      Cochain.tensor (rawTensorWordEval X M σ (n + 1)) (HomComplex.δ 0 1 σ)
    HomComplex.δ 0 1 (rawTensorWordEval X M σ (n + 2)) =
      (L + K).comp (Cochain.ofHom (MonObj.mul (X := M.X))) (add_zero 1) := by
  let L : Cochain
      (HomologicalComplex.tensorObj
        (CategoryTheory.MonoidalCategory.TensorPower.tensorPowObj X (n + 1)) X)
      (HomologicalComplex.tensorObj M.X M.X) 1 :=
    Cochain.tensor (HomComplex.δ 0 1 (rawTensorWordEval X M σ (n + 1))) σ
  let K : Cochain
      (HomologicalComplex.tensorObj
        (CategoryTheory.MonoidalCategory.TensorPower.tensorPowObj X (n + 1)) X)
      (HomologicalComplex.tensorObj M.X M.X) 1 :=
    Cochain.tensor (rawTensorWordEval X M σ (n + 1)) (HomComplex.δ 0 1 σ)
  change HomComplex.δ 0 1 (rawTensorWordEval X M σ (n + 2)) =
    (L + K).comp (Cochain.ofHom (MonObj.mul (X := M.X))) (add_zero 1)
  have hdiff : HomComplex.δ 0 1
      (Cochain.tensor (rawTensorWordEval X M σ (n + 1)) σ) = L + K := by
    apply HomComplex.Cochain.ext
    intro p q hpq
    change (HomComplex.δ 0 1
        (Cochain.tensor (rawTensorWordEval X M σ (n + 1)) σ)).v p q hpq =
      (Cochain.tensor (HomComplex.δ 0 1 (rawTensorWordEval X M σ (n + 1))) σ).v
          p q (by omega) +
        (Cochain.tensor (rawTensorWordEval X M σ (n + 1)) (HomComplex.δ 0 1 σ)).v
          p q (by omega)
    exact raw_tensor_rectangular_δ_v (rawTensorWordEval X M σ (n + 1)) σ p q hpq
  have hproduct : (rawTensorWordEval X M σ (n + 2) :
      Cochain (HomologicalComplex.tensorObj
        (CategoryTheory.MonoidalCategory.TensorPower.tensorPowObj X (n + 1)) X) M.X 0) =
      (Cochain.tensor (rawTensorWordEval X M σ (n + 1)) σ).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0) :=
    rawTensorWordEval_succ X M σ n
  exact (congrArg (fun z : Cochain (HomologicalComplex.tensorObj
          (CategoryTheory.MonoidalCategory.TensorPower.tensorPowObj X (n + 1)) X) M.X 0 =>
      HomComplex.δ 0 1 z) hproduct).trans
    ((HomComplex.δ_comp_ofHom (Cochain.tensor (rawTensorWordEval X M σ (n + 1)) σ)
      (MonObj.mul (X := M.X)) 1).trans
      (congrArg (fun z : Cochain (HomologicalComplex.tensorObj
          (CategoryTheory.MonoidalCategory.TensorPower.tensorPowObj X (n + 1)) X)
          (HomologicalComplex.tensorObj M.X M.X) 1 =>
        z.comp (Cochain.ofHom (MonObj.mul (X := M.X))) (add_zero 1)) hdiff))

/-- The internal Hom differential of the whole word evaluation is
the actual coproduct descent of every word's differential. This does not
identify it with the insertion term of total Cobar. -/
theorem rawTensorWordEvaluation_δ
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (σ : HomComplex.Cochain X M.X 0) (m : ℤ) :
    HomComplex.δ 0 m (rawTensorWordEvaluation X M σ) =
      HomComplex.Cochain.coproductDesc
        (fun n : ℕ => CategoryTheory.MonoidalCategory.TensorPower.tensorPowObj X n)
        m (fun n => HomComplex.δ 0 m (rawTensorWordEval X M σ n)) :=
  HomComplex.Cochain.coproductDesc_δ _ 0 m _

section Multiplication

variable [∀ X : CochainComplex (ModuleCat.{u} R) ℤ,
  PreservesColimitsOfShape (Discrete ℕ) (tensorLeft X)]
variable [∀ X : CochainComplex (ModuleCat.{u} R) ℤ,
  PreservesColimitsOfShape (Discrete ℕ) (tensorRight X)]

private theorem raw_tensor_word_ext
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    {A : CochainComplex (ModuleCat.{u} R) ℤ} (d : ℤ)
    (α β : Cochain
      (HomologicalComplex.tensorObj (tensorWordObj X) (tensorWordObj X)) A d)
    (h : ∀ m n : ℕ,
      (Cochain.ofHom (HomologicalComplex.tensorHom
        (tensorWordι X m) (tensorWordι X n))).comp α (zero_add d) =
      (Cochain.ofHom (HomologicalComplex.tensorHom
        (tensorWordι X m) (tensorWordι X n))).comp β (zero_add d)) : α = β := by
  let F : (Σ _ : ℕ, ℕ) → CochainComplex (ModuleCat.{u} R) ℤ := fun p =>
    CategoryTheory.MonoidalCategory.TensorPower.tensorPowObj X p.1 ⊗
      CategoryTheory.MonoidalCategory.TensorPower.tensorPowObj X p.2
  let e : HomologicalComplex.tensorObj (tensorWordObj X) (tensorWordObj X) ≅
      ∐ F := tensorWordDistrib X
  have hdesc : (Cochain.ofHom e.inv).comp α (zero_add d) =
      (Cochain.ofHom e.inv).comp β (zero_add d) := by
    apply Cochain.ext_of_precomp_sigma_ι
    intro p
    have hι : Sigma.ι F p ≫ e.inv =
        HomologicalComplex.tensorHom (tensorWordι X p.1) (tensorWordι X p.2) := by
      change Sigma.ι F p ≫ tensorWordDistribInv X = _
      exact Sigma.ι_comp_desc _ p
    simpa only [← Cochain.comp_assoc_of_first_is_zero_cochain,
      ← Cochain.ofHom_comp, hι] using h p.1 p.2
  have hh := congrArg (fun z : Cochain (∐ F) A d =>
    (Cochain.ofHom e.hom).comp z (zero_add d)) hdesc
  simpa only [← Cochain.comp_assoc_of_first_is_zero_cochain,
    ← Cochain.ofHom_comp, Iso.hom_inv_id, Cochain.id_comp] using hh

/-- The raw word evaluation preserves the actual concatenation on the
entire tensor-word carrier. This is proved from finite-word multiplication;
it is not an `IsMonHom` or differential-compatibility premise. -/
theorem rawTensorWordEvaluation_mul
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (σ : Cochain X M.X 0) :
    (Cochain.ofHom (tensorWordMul X)).comp
        (rawTensorWordEvaluation X M σ) (zero_add 0) =
      (Cochain.tensor (rawTensorWordEvaluation X M σ)
        (rawTensorWordEvaluation X M σ)).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0) := by
  apply raw_tensor_word_ext X 0
  intro m n
  have hμ : HomologicalComplex.tensorHom
      (tensorWordι X m) (tensorWordι X n) ≫ tensorWordMul X =
      (CategoryTheory.MonoidalCategory.TensorPower.tensorPowAddIso X m n).inv ≫
        tensorWordι X (m + n) := tensorWordMul_ι X m n
  have hleg :
      (Cochain.ofHom (HomologicalComplex.tensorHom
          (tensorWordι X m) (tensorWordι X n))).comp
        ((Cochain.ofHom (tensorWordMul X)).comp
          (rawTensorWordEvaluation X M σ) (zero_add 0)) (zero_add 0) =
      (Cochain.ofHom
        (CategoryTheory.MonoidalCategory.TensorPower.tensorPowAddIso X m n).inv).comp
        (rawTensorWordEval X M σ (m + n)) (zero_add 0) := by
    rw [← Cochain.comp_assoc_of_first_is_zero_cochain,
      ← Cochain.ofHom_comp, hμ, Cochain.ofHom_comp,
      Cochain.comp_assoc_of_first_is_zero_cochain, rawTensorWordEvaluation_ι]
  rw [hleg, rawTensorWordEval_add,
    ← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp,
    Iso.inv_hom_id, Cochain.id_comp,
    ← Cochain.comp_assoc_of_first_is_zero_cochain,
    Cochain.ofHom_tensorHom_comp_tensor,
    rawTensorWordEvaluation_ι, rawTensorWordEvaluation_ι]

omit [∀ X : CochainComplex (ModuleCat.{u} R) ℤ,
  PreservesColimitsOfShape (Discrete ℕ) (tensorLeft X)]
  [∀ X : CochainComplex (ModuleCat.{u} R) ℤ,
    PreservesColimitsOfShape (Discrete ℕ) (tensorRight X)] in
/-- The entire raw evaluation sends the actual empty-word unit to the
target unit, including when its generator is zero. -/
theorem rawTensorWordEvaluation_unit
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (σ : Cochain X M.X 0) :
    (Cochain.ofHom (tensorWordOne X)).comp
        (rawTensorWordEvaluation X M σ) (zero_add 0) =
      Cochain.ofHom (MonObj.one (X := M.X)) :=
  rawTensorWordEvaluation_ι X M σ 0

end Multiplication

end CochainComplex
