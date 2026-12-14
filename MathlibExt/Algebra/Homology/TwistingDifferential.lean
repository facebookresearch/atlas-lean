/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua, Avocado
-/
module

public import MathlibExt.Algebra.Homology.TwistingConvolutionLaws
public import MathlibExt.Algebra.Homology.Convolution.Differential

/-!
# ModuleCat specialization of the generic convolution owner

The original module-category statements and degree/sign conventions are
retained. Their proofs and constructions specialize the generic owner.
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
noncomputable def twistedDifferential {n : ℤ}
    (τ : HomComplex.Cochain C A 1) (f : HomComplex.Cochain C A n) :
    HomComplex.Cochain C A (n + 1) :=
  Convolution.twistedDifferential τ f

/-- The corresponding generic construction or law, specialized to modules. -/
@[simp]
theorem twistedDifferential_v {n : ℤ}
    (τ : HomComplex.Cochain C A 1) (f : HomComplex.Cochain C A n)
    (p q : ℤ) (hpq : p + (n + 1) = q) :
    (twistedDifferential τ f).v p q hpq =
      (HomComplex.δ n (n + 1) f).v p q hpq +
        (cast (congrArg (HomComplex.Cochain C A) (add_comm (1 : ℤ) n))
          (conv τ f)).v p q hpq -
        n.negOnePow • (conv f τ).v p q hpq := rfl

/-- The corresponding generic construction or law, specialized to modules. -/
theorem twistedDifferential_zero {n : ℤ}
    (τ : HomComplex.Cochain C A 1) :
    twistedDifferential τ (0 : HomComplex.Cochain C A n) = 0 := by
  exact Convolution.twistedDifferential_zero τ

/-- The corresponding generic construction or law, specialized to modules. -/
noncomputable def twistingCurvature (τ : HomComplex.Cochain C A 1) :
    HomComplex.Cochain C A (1 + 1) :=
  Convolution.twistingCurvature τ

/-- The corresponding generic construction or law, specialized to modules. -/
theorem twistedDifferential_sq_curvature {n : ℤ}
    (τ : HomComplex.Cochain C A 1) (f : HomComplex.Cochain C A n) :
    twistedDifferential τ (twistedDifferential τ f) =
      cast (congrArg (HomComplex.Cochain C A)
        (show (1 + 1) + n = (n + 1) + 1 by omega)) (conv (twistingCurvature τ) f) -
      cast (congrArg (HomComplex.Cochain C A)
        (show n + (1 + 1) = (n + 1) + 1 by omega)) (conv f (twistingCurvature τ)) := by
  exact Convolution.twistedDifferential_sq_curvature τ f

/-- The corresponding generic construction or law, specialized to modules. -/
theorem twistedDifferential_sq_zero {n : ℤ}
    (τ : HomComplex.Cochain C A 1) (f : HomComplex.Cochain C A n)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0) :
    twistedDifferential τ (twistedDifferential τ f) = 0 := by
  exact Convolution.twistedDifferential_sq_zero τ f hMC

end CochainComplex
