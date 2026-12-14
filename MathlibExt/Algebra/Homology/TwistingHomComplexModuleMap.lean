/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TwistingConvolutionTransport
public import MathlibExt.Algebra.Homology.TwistingHomComplexModule
public import MathlibExt.Algebra.Homology.Convolution.ModuleMap

/-! # ModuleCat specialization of generic R-linear twisting transport -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex

namespace CochainComplex.HomComplex.Cochain

variable {R : Type*} [CommRing R]
variable {C C' C'' A B B' : CochainComplex (ModuleCat R) ℤ} {n : ℤ}

/-- The corresponding generic R-linear cochain map or law. -/
def sourceTargetMapLinear (ψ : C' ⟶ C) (φ : A ⟶ B) :
    Cochain C A n →ₗ[R] Cochain C' B n :=
  Convolution.sourceTargetMapLinear ψ φ

/-- The corresponding generic R-linear cochain map or law. -/
@[simp]
theorem sourceTargetMapLinear_apply (ψ : C' ⟶ C) (φ : A ⟶ B) (f : Cochain C A n) :
    sourceTargetMapLinear ψ φ f = sourceTargetMap ψ φ f := by
  exact Convolution.sourceTargetMapLinear_apply ψ φ f

/-- The corresponding generic R-linear cochain map or law. -/
theorem sourceTargetMapLinear_id :
    sourceTargetMapLinear (n := n) (𝟙 C) (𝟙 A) = LinearMap.id := by
  exact Convolution.sourceTargetMapLinear_id

/-- The corresponding generic R-linear cochain map or law. -/
theorem sourceTargetMapLinear_comp (ψ₂ : C' ⟶ C) (φ₂ : A ⟶ B)
    (ψ₁ : C'' ⟶ C') (φ₁ : B ⟶ B') :
    (sourceTargetMapLinear (n := n) ψ₁ φ₁).comp (sourceTargetMapLinear ψ₂ φ₂) =
      sourceTargetMapLinear (ψ₁ ≫ ψ₂) (φ₂ ≫ φ₁) := by
  exact Convolution.sourceTargetMapLinear_comp ψ₂ φ₂ ψ₁ φ₁

end CochainComplex.HomComplex.Cochain

namespace CochainComplex

open HomComplex.Cochain

variable {R : Type*} [CommRing R]
variable {C C' C'' A B B' : CochainComplex (ModuleCat R) ℤ}
variable [∀ (X Y : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X Y]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
variable [∀ (W X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor₄ObjExt W X Y Z]
variable [∀ (X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ (X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasGoodTensorTensor₂₃ X Y Z]
variable [ComonObj C] [ComonObj C'] [ComonObj C'']
variable [MonObj A] [MonObj B] [MonObj B']

private theorem sourceTargetMap_rawMC (τ : HomComplex.Cochain C A 1)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0)
    (ψ : C' ⟶ C) [IsComonHom ψ] (φ : A ⟶ B) [IsMonHom φ] :
    HomComplex.δ 1 (1 + 1) (sourceTargetMap ψ φ τ) +
      conv (sourceTargetMap ψ φ τ) (sourceTargetMap ψ φ τ) = 0 := by
  exact Convolution.sourceTargetMap_rawMC τ hMC ψ φ

/-- The corresponding generic constructed map or law specialized to modules. -/
def twistedHomComplexModuleMap (τ : HomComplex.Cochain C A 1)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0)
    (ψ : C' ⟶ C) [IsComonHom ψ] (φ : A ⟶ B) [IsMonHom φ] :
    twistedHomComplexModule τ hMC ⟶
      twistedHomComplexModule (sourceTargetMap ψ φ τ)
        (by exact sourceTargetMap_rawMC τ hMC ψ φ) :=
  Convolution.twistedHomComplexModuleMap τ hMC ψ φ

/-- The corresponding generic constructed map or law specialized to modules. -/
@[simp]
theorem twistedHomComplexModuleMap_f_apply (τ : HomComplex.Cochain C A 1)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0)
    (ψ : C' ⟶ C) [IsComonHom ψ] (φ : A ⟶ B) [IsMonHom φ]
    (n : ℤ) (f : HomComplex.Cochain C A n) :
    ((twistedHomComplexModuleMap τ hMC ψ φ).f n).hom f = sourceTargetMap ψ φ f := by
  exact Convolution.twistedHomComplexModuleMap_f_apply τ hMC ψ φ n f

/-- The corresponding generic constructed map or law specialized to modules. -/
theorem twistedHomComplexModuleMap_id_f (τ : HomComplex.Cochain C A 1)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0) (n : ℤ) :
    (twistedHomComplexModuleMap τ hMC (𝟙 C) (𝟙 A)).f n =
      𝟙 (ModuleCat.of R (HomComplex.Cochain C A n)) := by
  exact Convolution.twistedHomComplexModuleMap_id_f τ hMC n

/-- The corresponding generic constructed map or law specialized to modules. -/
theorem twistedHomComplexModuleMap_comp_f (τ : HomComplex.Cochain C A 1)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0)
    (ψ₂ : C' ⟶ C) [IsComonHom ψ₂] (φ₂ : A ⟶ B) [IsMonHom φ₂]
    (ψ₁ : C'' ⟶ C') [IsComonHom ψ₁] (φ₁ : B ⟶ B') [IsMonHom φ₁] (n : ℤ) :
    ((twistedHomComplexModuleMap τ hMC ψ₂ φ₂) ≫
      (twistedHomComplexModuleMap (sourceTargetMap ψ₂ φ₂ τ)
        (by exact sourceTargetMap_rawMC τ hMC ψ₂ φ₂) ψ₁ φ₁)).f n =
      (twistedHomComplexModuleMap τ hMC (ψ₁ ≫ ψ₂) (φ₂ ≫ φ₁)).f n := by
  exact Convolution.twistedHomComplexModuleMap_comp_f τ hMC ψ₂ φ₂ ψ₁ φ₁ n

end CochainComplex
