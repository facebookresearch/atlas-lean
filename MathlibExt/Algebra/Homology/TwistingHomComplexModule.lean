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

public import MathlibExt.Algebra.Homology.TwistingDifferential
public import MathlibExt.Algebra.Homology.Convolution.Module

/-!
# ModuleCat specialization of the generic R-linear twisting complex

The original coefficient groups, raw operator, linear maps and complex
statements specialize the generic R-linear coefficient-category owner.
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
theorem conv_smul_left_R {m n : ℤ} (k : R)
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    conv (k • f) g = k • conv f g := by
  exact Convolution.conv_smul_left_R k f g

/-- The corresponding generic construction or law, specialized to modules. -/
theorem conv_smul_right_R {m n : ℤ} (k : R)
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    conv f (k • g) = k • conv f g := by
  exact Convolution.conv_smul_right_R k f g

/-- The corresponding generic construction or law, specialized to modules. -/
theorem twistedDifferential_add {n : ℤ}
    (τ : HomComplex.Cochain C A 1)
    (f g : HomComplex.Cochain C A n) :
    twistedDifferential τ (f + g) =
      twistedDifferential τ f + twistedDifferential τ g := by
  exact Convolution.twistedDifferential_add τ f g

/-- The corresponding generic construction or law, specialized to modules. -/
theorem twistedDifferential_smul {n : ℤ} (k : R)
    (τ : HomComplex.Cochain C A 1) (f : HomComplex.Cochain C A n) :
    twistedDifferential τ (k • f) = k • twistedDifferential τ f := by
  exact Convolution.twistedDifferential_smul k τ f

/-- The corresponding generic construction or law, specialized to modules. -/
noncomputable def twistedDifferentialLinear
    (τ : HomComplex.Cochain C A 1) (n m : ℤ) :
    HomComplex.Cochain C A n →ₗ[R] HomComplex.Cochain C A m :=
  Convolution.twistedDifferentialLinear τ n m

/-- The corresponding generic construction or law, specialized to modules. -/
noncomputable def twistedHomComplexModule
    (τ : HomComplex.Cochain C A 1)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0) :
    CochainComplex (ModuleCat R) ℤ :=
  Convolution.twistedHomComplexModule τ hMC

/-- The corresponding generic construction or law, specialized to modules. -/
@[simp]
theorem twistedHomComplexModule_X (τ : HomComplex.Cochain C A 1)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0) (n : ℤ) :
    (twistedHomComplexModule τ hMC).X n =
      ModuleCat.of R (HomComplex.Cochain C A n) := by
  exact Convolution.twistedHomComplexModule_X τ hMC n

/-- The corresponding generic construction or law, specialized to modules. -/
@[simp]
theorem twistedHomComplexModule_d_apply (τ : HomComplex.Cochain C A 1)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0) (n m : ℤ)
    (f : HomComplex.Cochain C A n) :
    ((twistedHomComplexModule τ hMC).d n m) f =
      (if h : n + 1 = m then
        cast (congrArg (HomComplex.Cochain C A) h)
          (twistedDifferential τ f)
      else 0) := by
  exact Convolution.twistedHomComplexModule_d_apply τ hMC n m f

end CochainComplex
