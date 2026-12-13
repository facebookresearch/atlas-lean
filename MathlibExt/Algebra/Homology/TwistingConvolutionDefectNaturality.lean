/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TwistingConvolutionDefect

/-!
# Source naturality of coefficient convolution defects

Genuine dg coalgebra source maps preserve convolution. They therefore
transport the defect of an arbitrary coefficient complex map to the same
defect on the precomposed factors. Source composition and coefficient
composition retain this map, including the mixed source/coefficient square.

Curvature of the fully transported odd cochain is the transported original
curvature plus the coefficient defect on the precomposed factors. No algebra
map hypothesis is imposed on the coefficient map. Componentwise epic source
maps reflect vanishing of the defect.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomComplex.Cochain

variable {V : Type u} [Category.{v} V] [Preadditive V]
  {C C' C'' A B E : CochainComplex V ℤ} {n : ℤ}

private theorem sourceTargetMap_comp_apply_aux (ψ₂ : C' ⟶ C) (φ₂ : A ⟶ B)
    (ψ₁ : C'' ⟶ C') (φ₁ : B ⟶ E) (f : Cochain C A n) :
    sourceTargetMap ψ₁ φ₁ (sourceTargetMap ψ₂ φ₂ f) =
      sourceTargetMap (ψ₁ ≫ ψ₂) (φ₂ ≫ φ₁) f := by
  simpa only [AddMonoidHom.comp_apply] using
    congrArg (fun L : Cochain C A n →+ Cochain C'' E n => L f)
      (sourceTargetMap_comp ψ₂ φ₂ ψ₁ φ₁)

private theorem coefficientThenSource (ψ : C' ⟶ C) (φ : A ⟶ B) (f : Cochain C A n) :
    sourceTargetMap ψ (𝟙 B) (sourceTargetMap (𝟙 C) φ f) = sourceTargetMap ψ φ f := by
  simpa only [Category.id_comp, Category.comp_id] using
    sourceTargetMap_comp_apply_aux (𝟙 C) φ ψ (𝟙 B) f

private theorem sourceThenCoefficient (ψ : C' ⟶ C) (φ : A ⟶ B) (f : Cochain C A n) :
    sourceTargetMap (𝟙 C') φ (sourceTargetMap ψ (𝟙 A) f) = sourceTargetMap ψ φ f := by
  simpa only [Category.id_comp, Category.comp_id] using
    sourceTargetMap_comp_apply_aux ψ (𝟙 A) (𝟙 C') φ f

/-- Independent source and coefficient maps commute on the actual homogeneous cochain. -/
theorem sourceTargetMap_mixed (ψ : C' ⟶ C) (φ : A ⟶ B) (f : Cochain C A n) :
    sourceTargetMap ψ (𝟙 B) (sourceTargetMap (𝟙 C) φ f) =
      sourceTargetMap (𝟙 C') φ (sourceTargetMap ψ (𝟙 A) f) := by
  rw [coefficientThenSource, sourceThenCoefficient]

end HomComplex.Cochain

namespace CochainComplex

open HomComplex.Cochain MonoidalCategory

variable {R : Type*} [CommRing R]
  {C C' C'' A B E : CochainComplex (ModuleCat R) ℤ}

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

variable [ComonObj C] [ComonObj C'] [ComonObj C''] [MonObj A] [MonObj B] [MonObj E]

/-- A genuine coalgebra source map preserves the defect of an arbitrary coefficient map. -/
theorem coefficientConvolutionDefect_source (ψ : C' ⟶ C) [IsComonHom ψ] (φ : A ⟶ B)
    {m n : ℤ} (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    sourceTargetMap ψ (𝟙 B) (coefficientConvolutionDefect φ f g) =
      coefficientConvolutionDefect φ (sourceTargetMap ψ (𝟙 A) f)
        (sourceTargetMap ψ (𝟙 A) g) := by
  dsimp only [coefficientConvolutionDefect]
  rw [map_sub, sourceTargetMap_conv ψ (𝟙 B), sourceTargetMap_mixed ψ φ f,
    sourceTargetMap_mixed ψ φ g, sourceTargetMap_mixed ψ φ (conv f g),
    sourceTargetMap_conv ψ (𝟙 A) f g]

/-- Composing genuine source maps retains the same original defect and its transport. -/
theorem coefficientConvolutionDefect_source_comp (ψ₂ : C' ⟶ C) [IsComonHom ψ₂]
    (ψ₁ : C'' ⟶ C') [IsComonHom ψ₁] (φ : A ⟶ B)
    {m n : ℤ} (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    coefficientConvolutionDefect φ
        (sourceTargetMap ψ₁ (𝟙 A) (sourceTargetMap ψ₂ (𝟙 A) f))
        (sourceTargetMap ψ₁ (𝟙 A) (sourceTargetMap ψ₂ (𝟙 A) g)) =
      sourceTargetMap (ψ₁ ≫ ψ₂) (𝟙 B) (coefficientConvolutionDefect φ f g) := by
  rw [← coefficientConvolutionDefect_source ψ₁ φ,
    ← coefficientConvolutionDefect_source ψ₂ φ]
  simpa only [Category.comp_id] using
    sourceTargetMap_comp_apply_aux ψ₂ (𝟙 B) ψ₁ (𝟙 B) (coefficientConvolutionDefect φ f g)

/-- Coefficient composition and genuine source change give the same defect decomposition. -/
theorem coefficientConvolutionDefect_comp_source (ψ : C' ⟶ C) [IsComonHom ψ]
    (φ : A ⟶ B) (χ : B ⟶ E) {m n : ℤ}
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    sourceTargetMap ψ (𝟙 E) (coefficientConvolutionDefect (φ ≫ χ) f g) =
      coefficientConvolutionDefect χ (sourceTargetMap ψ φ f) (sourceTargetMap ψ φ g) +
        sourceTargetMap (𝟙 C') χ (coefficientConvolutionDefect φ
          (sourceTargetMap ψ (𝟙 A) f) (sourceTargetMap ψ (𝟙 A) g)) := by
  rw [coefficientConvolutionDefect_source ψ (φ ≫ χ), coefficientConvolutionDefect_comp,
    sourceThenCoefficient ψ φ f, sourceThenCoefficient ψ φ g]

/-- An epic source change reflects the vanishing of the same coefficient defect. -/
theorem coefficientConvolutionDefect_source_eq_zero_iff (ψ : C' ⟶ C) [IsComonHom ψ]
    [∀ i, Epi (ψ.f i)] (φ : A ⟶ B) {m n : ℤ}
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    coefficientConvolutionDefect φ (sourceTargetMap ψ (𝟙 A) f)
        (sourceTargetMap ψ (𝟙 A) g) = 0 ↔ coefficientConvolutionDefect φ f g = 0 := by
  rw [← coefficientConvolutionDefect_source ψ φ]
  constructor
  · intro h
    apply sourceTargetMap_injective ψ (𝟙 B)
    simpa only [map_zero] using h
  · intro h
    rw [h, map_zero]

/-- Full source/coefficient transport has exactly the coefficient defect on the source factors. -/
theorem coefficientCurvature_defect_source (ψ : C' ⟶ C) [IsComonHom ψ]
    (φ : A ⟶ B) (τ : HomComplex.Cochain C A 1) :
    HomComplex.δ 1 2 (sourceTargetMap ψ φ τ) +
        conv (sourceTargetMap ψ φ τ) (sourceTargetMap ψ φ τ) =
      sourceTargetMap ψ φ (HomComplex.δ 1 2 τ + conv τ τ) +
        coefficientConvolutionDefect φ (sourceTargetMap ψ (𝟙 A) τ)
          (sourceTargetMap ψ (𝟙 A) τ) := by
  have h := coefficientCurvature_defect φ (sourceTargetMap ψ (𝟙 A) τ)
  simp only [sourceThenCoefficient] at h
  rw [sourceTargetMap_curvature ψ (𝟙 A) τ] at h
  simpa only [sourceThenCoefficient] using h

/-- Integer scalar defects retain their original quadratic coefficient after source change. -/
theorem coefficientConvolutionDefect_intScalar_source (ψ : C' ⟶ C) [IsComonHom ψ]
    (a : ℤ) {m n : ℤ} (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    sourceTargetMap ψ (𝟙 A) (coefficientConvolutionDefect (a • 𝟙 A) f g) =
      (a * a - a) • conv (sourceTargetMap ψ (𝟙 A) f) (sourceTargetMap ψ (𝟙 A) g) := by
  rw [coefficientConvolutionDefect_source ψ (a • 𝟙 A), coefficientConvolutionDefect_intScalar]

/-- Scalar curvature on the changed source has the same quadratic correction. -/
theorem coefficientCurvature_intScalar_source (ψ : C' ⟶ C) [IsComonHom ψ]
    (a : ℤ) (τ : HomComplex.Cochain C A 1) :
    HomComplex.δ 1 2 (a • sourceTargetMap ψ (𝟙 A) τ) +
        conv (a • sourceTargetMap ψ (𝟙 A) τ) (a • sourceTargetMap ψ (𝟙 A) τ) =
      a • sourceTargetMap ψ (𝟙 A) (HomComplex.δ 1 2 τ + conv τ τ) +
        (a * a - a) • conv (sourceTargetMap ψ (𝟙 A) τ) (sourceTargetMap ψ (𝟙 A) τ) := by
  rw [coefficientCurvature_intScalar, sourceTargetMap_curvature ψ (𝟙 A) τ]

end CochainComplex
