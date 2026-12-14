/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplexCochainTransport
public import MathlibExt.Algebra.Homology.TwistingConvolutionLaws
public import MathlibExt.Algebra.Homology.Convolution.Transport

/-! # ModuleCat specialization of generic convolution transport -/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory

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

  (ψ : C' ⟶ C) [IsComonHom ψ] (φ : A ⟶ B) [IsMonHom φ]


/-- The generic transport law specialized to the original modules. -/
theorem sourceTargetMap_conv {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) :
    sourceTargetMap ψ φ (conv f g) =
      conv (sourceTargetMap ψ φ f) (sourceTargetMap ψ φ g) := by
  exact Convolution.sourceTargetMap_conv ψ φ f g

/-- The generic transport law specialized to the original modules. -/
theorem sourceTargetMap_curvature (τ : HomComplex.Cochain C A 1) :
    HomComplex.δ 1 2 (sourceTargetMap ψ φ τ) +
        conv (sourceTargetMap ψ φ τ) (sourceTargetMap ψ φ τ) =
      sourceTargetMap ψ φ (HomComplex.δ 1 2 τ + conv τ τ) := by
  exact Convolution.sourceTargetMap_curvature ψ φ τ

/-- The generic transport law specialized to the original modules. -/
theorem sourceTargetMap_curvature_eq_zero_iff (τ : HomComplex.Cochain C A 1)
    [∀ i, Epi (ψ.f i)] [∀ j, Mono (φ.f j)] :
    HomComplex.δ 1 2 (sourceTargetMap ψ φ τ) +
        conv (sourceTargetMap ψ φ τ) (sourceTargetMap ψ φ τ) = 0 ↔
      HomComplex.δ 1 2 τ + conv τ τ = 0 := by
  exact Convolution.sourceTargetMap_curvature_eq_zero_iff ψ φ τ

end CochainComplex
