/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplexCochainTransport
public import MathlibExt.Algebra.Homology.Convolution.Laws

/-! # Generic source and coefficient transport of native convolution -/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v

namespace CochainComplex.Convolution

open HomComplex.Cochain MonoidalCategory

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V]
  [MonoidalCategory V] [MonoidalPreadditive V]
  {C C' A B : CochainComplex V ℤ}

variable [∀ (X₁ X₂ : GradedObject ℤ V), GradedObject.HasTensor X₁ X₂]
  [∀ (X : V), PreservesColimit (Functor.empty.{0} V)
    ((curriedTensor V).obj X)]
  [∀ (X : V), PreservesColimit (Functor.empty.{0} V)
    ((curriedTensor V).flip.obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ V),
    GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ V),
    GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ V),
    GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

variable [ComonObj C] [ComonObj C'] [MonObj A] [MonObj B]
  (ψ : C' ⟶ C) [IsComonHom ψ] (φ : A ⟶ B) [IsMonHom φ]

/-- Coalgebra and algebra maps preserve the same signed convolution in every degree. -/
theorem sourceTargetMap_conv {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) :
    sourceTargetMap ψ φ (conv f g) =
      conv (sourceTargetMap ψ φ f) (sourceTargetMap ψ φ g) := by
  simp only [sourceTargetMap_apply]
  rw [conv_postcomp, conv_precomp]

/-- The original degree-two Maurer–Cartan curvature is transported as an actual cochain. -/
theorem sourceTargetMap_curvature (τ : HomComplex.Cochain C A 1) :
    HomComplex.δ 1 2 (sourceTargetMap ψ φ τ) +
        conv (sourceTargetMap ψ φ τ) (sourceTargetMap ψ φ τ) =
      sourceTargetMap ψ φ (HomComplex.δ 1 2 τ + conv τ τ) := by
  simp only [map_add, sourceTargetMap_δ, sourceTargetMap_conv]

/-- Under componentwise epic/monic hypotheses, transport reflects the curvature equation. -/
theorem sourceTargetMap_curvature_eq_zero_iff (τ : HomComplex.Cochain C A 1)
    [∀ i, Epi (ψ.f i)] [∀ j, Mono (φ.f j)] :
    HomComplex.δ 1 2 (sourceTargetMap ψ φ τ) +
        conv (sourceTargetMap ψ φ τ) (sourceTargetMap ψ φ τ) = 0 ↔
      HomComplex.δ 1 2 τ + conv τ τ = 0 := by
  rw [sourceTargetMap_curvature]
  constructor
  · intro h
    apply sourceTargetMap_injective ψ φ
    simpa only [map_zero] using h
  · intro h
    rw [h, map_zero]

end CochainComplex.Convolution
