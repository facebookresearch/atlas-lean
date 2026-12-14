/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TwistingConvolutionLaws
public import MathlibExt.Algebra.Homology.Convolution.Unit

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
noncomputable def convOne : HomComplex.Cochain C A 0 :=
  Convolution.convOne

/-- The corresponding generic construction or law, specialized to modules. -/
theorem convOne_δ :
    HomComplex.δ 0 1 (convOne (R := R) (C := C) (A := A)) = 0 := by
  exact Convolution.convOne_δ

/-- The corresponding generic construction or law, specialized to modules. -/
theorem conv_one_left {n : ℤ} (f : HomComplex.Cochain C A n) :
    cast (congrArg (HomComplex.Cochain C A) (zero_add n))
      (conv (convOne (R := R) (C := C) (A := A)) f) = f := by
  exact Convolution.conv_one_left f

/-- The corresponding generic construction or law, specialized to modules. -/
theorem conv_one_right {n : ℤ} (f : HomComplex.Cochain C A n) :
    cast (congrArg (HomComplex.Cochain C A) (add_zero n))
      (conv f (convOne (R := R) (C := C) (A := A))) = f := by
  exact Convolution.conv_one_right f

end CochainComplex
