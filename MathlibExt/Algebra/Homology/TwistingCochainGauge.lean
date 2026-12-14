/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TwistingDifferentialIntertwiner
public import MathlibExt.Algebra.Homology.TwistingConvolutionUnit
public import MathlibExt.Algebra.Homology.Convolution.Gauge

/-!
# ModuleCat specialization of the generic convolution gauge owner

The original module-category statements, inverse laws and component formulas
specialize the generic coefficient-category constructions without new inputs.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {C A : CochainComplex (ModuleCat R) ℤ}
variable [∀ (X Y : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X Y]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
variable [∀ (W X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor₄ObjExt W X Y Z]
variable [∀ (X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ (X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasGoodTensorTensor₂₃ X Y Z]
variable [MonObj A] [ComonObj C]

/-- The corresponding generic construction or law, specialized to modules. -/
def gaugeTwist (τ : HomComplex.Cochain C A 1) (u v : HomComplex.Cochain C A 0) :
    HomComplex.Cochain C A 1 :=
  Convolution.gaugeTwist τ u v

/-- The corresponding generic construction or law, specialized to modules. -/
theorem gaugeTwist_mul_source (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (hvu : conv v u = convOne (R := R) (C := C) (A := A)) :
    conv (gaugeTwist τ u v) u = conv u τ - HomComplex.δ 0 1 u := by
  exact Convolution.gaugeTwist_mul_source τ u v hvu

/-- The corresponding generic construction or law, specialized to modules. -/
theorem gaugeTwist_intertwiner (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (hvu : conv v u = convOne (R := R) (C := C) (A := A)) :
    mixedTwistedDifferential (gaugeTwist τ u v) τ u = 0 := by
  exact Convolution.gaugeTwist_intertwiner τ u v hvu

/-- The corresponding generic construction or law, specialized to modules. -/
theorem gaugeTwist_inverse_intertwiner (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (huv : conv u v = convOne (R := R) (C := C) (A := A))
    (hvu : conv v u = convOne (R := R) (C := C) (A := A)) :
    mixedTwistedDifferential τ (gaugeTwist τ u v) v = 0 := by
  exact Convolution.gaugeTwist_inverse_intertwiner τ u v huv hvu

/-- The corresponding generic construction or law, specialized to modules. -/
theorem gaugeTwist_twistedDifferential {n : ℤ} (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (huv : conv u v = convOne (R := R) (C := C) (A := A))
    (hvu : conv v u = convOne (R := R) (C := C) (A := A))
    (f : HomComplex.Cochain C A n) :
    twistedDifferential (gaugeTwist τ u v) (twistConjugate u v f) =
      twistConjugate u v (twistedDifferential τ f) := by
  exact Convolution.gaugeTwist_twistedDifferential τ u v huv hvu f

/-- The corresponding generic construction or law, specialized to modules. -/
theorem gaugeTwist_curvature (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (huv : conv u v = convOne (R := R) (C := C) (A := A))
    (hvu : conv v u = convOne (R := R) (C := C) (A := A)) :
    twistingCurvature (gaugeTwist τ u v) = twistConjugate u v (twistingCurvature τ) := by
  exact Convolution.gaugeTwist_curvature τ u v huv hvu

/-- The corresponding generic construction or law, specialized to modules. -/
theorem twistConjugate_inverse {n : ℤ} (u v : HomComplex.Cochain C A 0)
    (hvu : conv v u = convOne (R := R) (C := C) (A := A))
    (f : HomComplex.Cochain C A n) :
    twistConjugate v u (twistConjugate u v f) = f := by
  exact Convolution.twistConjugate_inverse u v hvu f

/-- The corresponding generic construction or law, specialized to modules. -/
theorem gaugeTwist_curvature_eq_zero_iff (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (huv : conv u v = convOne (R := R) (C := C) (A := A))
    (hvu : conv v u = convOne (R := R) (C := C) (A := A)) :
    twistingCurvature (gaugeTwist τ u v) = 0 ↔ twistingCurvature τ = 0 := by
  exact Convolution.gaugeTwist_curvature_eq_zero_iff τ u v huv hvu

/-- The corresponding generic construction or law, specialized to modules. -/
theorem eq_gaugeTwist_of_intertwiner (σ τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (hu : mixedTwistedDifferential σ τ u = 0)
    (huv : conv u v = convOne (R := R) (C := C) (A := A)) :
    σ = gaugeTwist τ u v := by
  exact Convolution.eq_gaugeTwist_of_intertwiner σ τ u v hu huv

/-- The corresponding generic construction or law, specialized to modules. -/
theorem gaugeTwist_comp (τ : HomComplex.Cochain C A 1)
    (u₁ v₁ u₂ v₂ : HomComplex.Cochain C A 0)
    (huv₁ : conv u₁ v₁ = convOne (R := R) (C := C) (A := A))
    (hvu₁ : conv v₁ u₁ = convOne (R := R) (C := C) (A := A))
    (huv₂ : conv u₂ v₂ = convOne (R := R) (C := C) (A := A))
    (hvu₂ : conv v₂ u₂ = convOne (R := R) (C := C) (A := A)) :
    gaugeTwist (gaugeTwist τ u₁ v₁) u₂ v₂ =
      gaugeTwist τ (conv u₂ u₁) (conv v₁ v₂) := by
  exact Convolution.gaugeTwist_comp τ u₁ v₁ u₂ v₂ huv₁ hvu₁ huv₂ hvu₂

end CochainComplex
