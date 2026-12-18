/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TwistingConvolutionTransport
public import Mathlib.Tactic.Abel

/-!
# Coefficient defects of convolution and curvature

An arbitrary coefficient complex map preserves the Hom differential but may
fail to preserve convolution. Its defect is the convolution of the transported
factors minus transport of their convolution. Under composition, the new defect
is the defect of the second map plus transport of the first defect.

The same quantity measures failure to preserve degree-two curvature. Integer
scalar maps have defect (a*a-a) times the original product, without any algebra
map hypothesis. In particular, a square-zero odd cochain has linearly
transported curvature under every integer scalar.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomComplex.Cochain

variable {V : Type u} [Category.{v} V] [Preadditive V]
  {C A : CochainComplex V ℤ} {n : ℤ}

/-- The actual integer scalar coefficient map acts on every homogeneous cochain. -/
theorem sourceTargetMap_intScalar (a : ℤ) (f : Cochain C A n) :
    sourceTargetMap (𝟙 C) (a • 𝟙 A) f = a • f := by
  apply HomComplex.Cochain.ext
  intro i j hij
  simp only [sourceTargetMap_v, HomologicalComplex.zsmul_f_apply,
    HomologicalComplex.id_f, Category.id_comp, Preadditive.comp_zsmul,
    Category.comp_id, HomComplex.Cochain.smul_v]

end HomComplex.Cochain

namespace CochainComplex

open HomComplex.Cochain MonoidalCategory

variable {R : Type*} [CommRing R]
  {C A B E : CochainComplex (ModuleCat R) ℤ}

variable [∀ (X₁ X₂ : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X₁ X₂]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
    GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
    GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
    GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

variable [ComonObj C] [MonObj A] [MonObj B] [MonObj E]

/-- Failure of an arbitrary coefficient complex map to preserve the original convolution. -/
def coefficientConvolutionDefect (φ : A ⟶ B) {m n : ℤ}
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    HomComplex.Cochain C B (m + n) :=
  conv (sourceTargetMap (𝟙 C) φ f) (sourceTargetMap (𝟙 C) φ g) -
    sourceTargetMap (𝟙 C) φ (conv f g)

/-- The identity coefficient map has zero convolution defect. -/
@[simp]
theorem coefficientConvolutionDefect_id {m n : ℤ}
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    coefficientConvolutionDefect (𝟙 A) f g = 0 := by
  simp only [coefficientConvolutionDefect, sourceTargetMap_id, AddMonoidHom.id_apply, sub_self]

/-- A genuine algebra map has zero defect by the original signed convolution naturality. -/
theorem coefficientConvolutionDefect_of_isMonHom (φ : A ⟶ B) [IsMonHom φ]
    {m n : ℤ} (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    coefficientConvolutionDefect φ f g = 0 := by
  rw [coefficientConvolutionDefect, ← sourceTargetMap_conv (𝟙 C) φ f g, sub_self]

/-- Composition transports the first defect and adds the defect of the second map. -/
theorem coefficientConvolutionDefect_comp (φ : A ⟶ B) (ψ : B ⟶ E)
    {m n : ℤ} (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    coefficientConvolutionDefect (φ ≫ ψ) f g =
      coefficientConvolutionDefect ψ (sourceTargetMap (𝟙 C) φ f)
          (sourceTargetMap (𝟙 C) φ g) +
        sourceTargetMap (𝟙 C) ψ (coefficientConvolutionDefect φ f g) := by
  have h (k : ℤ) (z : HomComplex.Cochain C A k) :
      sourceTargetMap (𝟙 C) ψ (sourceTargetMap (𝟙 C) φ z) =
        sourceTargetMap (𝟙 C) (φ ≫ ψ) z := by
    simpa only [AddMonoidHom.comp_apply, Category.id_comp] using
      congrArg (fun L : HomComplex.Cochain C A k →+ HomComplex.Cochain C E k => L z)
        (sourceTargetMap_comp (𝟙 C) φ (𝟙 C) ψ)
  simp only [coefficientConvolutionDefect, map_sub, h]
  abel

/-- Curvature is transported with precisely the original convolution defect. -/
theorem coefficientCurvature_defect (φ : A ⟶ B) (τ : HomComplex.Cochain C A 1) :
    HomComplex.δ 1 2 (sourceTargetMap (𝟙 C) φ τ) +
        conv (sourceTargetMap (𝟙 C) φ τ) (sourceTargetMap (𝟙 C) φ τ) =
      sourceTargetMap (𝟙 C) φ (HomComplex.δ 1 2 τ + conv τ τ) +
        coefficientConvolutionDefect φ τ τ := by
  simp only [coefficientConvolutionDefect, map_add, sourceTargetMap_δ]
  abel

/-- Integer scalar multiplication distributes through the first convolution factor. -/
theorem conv_intScalar_left (a : ℤ) {m n : ℤ}
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    conv (a • f) g = a • conv f g := by
  let L : HomComplex.Cochain C A m →+ HomComplex.Cochain C A (m + n) :=
    { toFun := fun h => conv h g
      map_zero' := conv_zero_left g
      map_add' := fun h k => conv_add_left h k g }
  exact map_zsmul L a f

/-- Integer scalar multiplication distributes through the second convolution factor. -/
theorem conv_intScalar_right (a : ℤ) {m n : ℤ}
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    conv f (a • g) = a • conv f g := by
  let L : HomComplex.Cochain C A n →+ HomComplex.Cochain C A (m + n) :=
    { toFun := fun h => conv f h
      map_zero' := conv_zero_right f
      map_add' := fun h k => conv_add_right f h k }
  exact map_zsmul L a g

/-- The scalar coefficient defect is (a*a-a) times the same original product. -/
theorem coefficientConvolutionDefect_intScalar (a : ℤ) {m n : ℤ}
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    coefficientConvolutionDefect (a • 𝟙 A) f g = (a * a - a) • conv f g := by
  simp only [coefficientConvolutionDefect, sourceTargetMap_intScalar,
    conv_intScalar_left, conv_intScalar_right, smul_smul, sub_smul]

/-- Integer scalar transport has the exact quadratic correction to curvature. -/
theorem coefficientCurvature_intScalar (a : ℤ) (τ : HomComplex.Cochain C A 1) :
    HomComplex.δ 1 2 (a • τ) + conv (a • τ) (a • τ) =
      a • (HomComplex.δ 1 2 τ + conv τ τ) + (a * a - a) • conv τ τ := by
  simpa only [sourceTargetMap_intScalar, coefficientConvolutionDefect_intScalar] using
    coefficientCurvature_defect (a • 𝟙 A) τ

/-- A square-zero odd cochain has linearly transported curvature for every integer scalar. -/
theorem coefficientCurvature_intScalar_of_square_zero (a : ℤ)
    (τ : HomComplex.Cochain C A 1) (hτ : conv τ τ = 0) :
    HomComplex.δ 1 2 (a • τ) + conv (a • τ) (a • τ) = a • HomComplex.δ 1 2 τ := by
  simpa only [hτ, add_zero, smul_zero] using coefficientCurvature_intScalar a τ

end CochainComplex
