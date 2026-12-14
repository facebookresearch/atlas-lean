/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TwistingDifferential
public import MathlibExt.Algebra.Homology.Convolution.Intertwiner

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
def mixedTwistedDifferential {n : ℤ} (σ τ : HomComplex.Cochain C A 1)
    (f : HomComplex.Cochain C A n) : HomComplex.Cochain C A (n + 1) :=
  Convolution.mixedTwistedDifferential σ τ f

/-- The corresponding generic construction or law, specialized to modules. -/
theorem mixedTwistedDifferential_self {n : ℤ} (τ : HomComplex.Cochain C A 1)
    (f : HomComplex.Cochain C A n) :
    mixedTwistedDifferential τ τ f = twistedDifferential τ f := by
  exact Convolution.mixedTwistedDifferential_self τ f

/-- The corresponding generic construction or law, specialized to modules. -/
theorem mixedTwistedDifferential_product {m n : ℤ}
    (σ ρ τ : HomComplex.Cochain C A 1)
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    mixedTwistedDifferential σ τ (conv f g) =
      cast (congrArg (HomComplex.Cochain C A)
        (show (m + 1) + n = m + n + 1 by omega))
          (conv (mixedTwistedDifferential σ ρ f) g) +
      m.negOnePow • cast (congrArg (HomComplex.Cochain C A)
        (show m + (n + 1) = m + n + 1 by omega))
          (conv f (mixedTwistedDifferential ρ τ g)) := by
  exact Convolution.mixedTwistedDifferential_product σ ρ τ f g

/-- The corresponding generic construction or law, specialized to modules. -/
theorem mixedTwistedDifferential_intertwiner_comp
    (σ ρ τ : HomComplex.Cochain C A 1) (u v : HomComplex.Cochain C A 0)
    (hu : mixedTwistedDifferential σ τ u = 0)
    (hv : mixedTwistedDifferential ρ σ v = 0) :
    mixedTwistedDifferential ρ τ (conv v u) = 0 := by
  exact Convolution.mixedTwistedDifferential_intertwiner_comp σ ρ τ u v hu hv

/-- The corresponding generic construction or law, specialized to modules. -/
theorem twistingCurvature_intertwines (σ τ : HomComplex.Cochain C A 1)
    (u : HomComplex.Cochain C A 0)
    (hu : mixedTwistedDifferential σ τ u = 0) :
    conv (twistingCurvature σ) u = conv u (twistingCurvature τ) := by
  exact Convolution.twistingCurvature_intertwines σ τ u hu

/-- The corresponding generic construction or law, specialized to modules. -/
def twistConjugate {n : ℤ} (u v : HomComplex.Cochain C A 0)
    (f : HomComplex.Cochain C A n) : HomComplex.Cochain C A n :=
  Convolution.twistConjugate u v f

/-- The corresponding generic construction or law, specialized to modules. -/
theorem twistConjugate_twistedDifferential {n : ℤ}
    (σ τ : HomComplex.Cochain C A 1) (u v : HomComplex.Cochain C A 0)
    (hu : mixedTwistedDifferential σ τ u = 0)
    (hv : mixedTwistedDifferential τ σ v = 0) (f : HomComplex.Cochain C A n) :
    twistedDifferential σ (twistConjugate u v f) =
      twistConjugate u v (twistedDifferential τ f) := by
  exact Convolution.twistConjugate_twistedDifferential σ τ u v hu hv f

/-- The corresponding generic construction or law, specialized to modules. -/
theorem twistConjugate_comp {n : ℤ}
    (u₁ v₁ u₂ v₂ : HomComplex.Cochain C A 0) (f : HomComplex.Cochain C A n) :
    twistConjugate u₂ v₂ (twistConjugate u₁ v₁ f) =
      twistConjugate (conv u₂ u₁) (conv v₁ v₂) f := by
  exact Convolution.twistConjugate_comp u₁ v₁ u₂ v₂ f

/-- The corresponding generic construction or law, specialized to modules. -/
theorem twistConjugate_curvature (σ τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (hu : mixedTwistedDifferential σ τ u = 0) :
    twistConjugate u v (twistingCurvature τ) =
      conv (twistingCurvature σ) (conv u v) := by
  exact Convolution.twistConjugate_curvature σ τ u v hu

end CochainComplex
