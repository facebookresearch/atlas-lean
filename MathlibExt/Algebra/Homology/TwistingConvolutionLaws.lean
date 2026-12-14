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

public import MathlibExt.RingTheory.DifferentialGraded.TwistingCochain
public import MathlibExt.Algebra.Homology.Convolution.Laws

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
theorem conv_leibniz {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) :
    HomComplex.δ (m + n) (m + n + 1) (conv f g) =
      (((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
        (HomComplex.Cochain.tensor (HomComplex.δ m (m + 1) f) g)
        (by omega : (0 : ℤ) + (m + 1 + n) = m + n + 1)).comp
        (HomComplex.Cochain.ofHom (MonObj.mul (X := A)))
        (by omega : (m + n + 1) + 0 = m + n + 1)) +
      m.negOnePow • ((((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
        (HomComplex.Cochain.tensor f (HomComplex.δ n (n + 1) g))
        (by omega : (0 : ℤ) + (m + (n + 1)) = m + n + 1)).comp
        (HomComplex.Cochain.ofHom (MonObj.mul (X := A)))
        (by omega : (m + n + 1) + 0 = m + n + 1))) := by
  exact Convolution.conv_leibniz f g

/-- The corresponding generic construction or law, specialized to modules. -/
theorem conv_add_left {m n : ℤ} (f₁ f₂ : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) :
    conv (f₁ + f₂) g = conv f₁ g + conv f₂ g := by
  exact Convolution.conv_add_left f₁ f₂ g

/-- The corresponding generic construction or law, specialized to modules. -/
theorem conv_add_right {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g₁ g₂ : HomComplex.Cochain C A n) :
    conv f (g₁ + g₂) = conv f g₁ + conv f g₂ := by
  exact Convolution.conv_add_right f g₁ g₂

/-- The corresponding generic construction or law, specialized to modules. -/
theorem conv_smul_left {m n : ℤ} (k : ℤˣ)
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    conv (k • f) g = k • conv f g := by
  exact Convolution.conv_smul_left k f g

/-- The corresponding generic construction or law, specialized to modules. -/
theorem conv_smul_right {m n : ℤ} (k : ℤˣ)
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    conv f (k • g) = k • conv f g := by
  exact Convolution.conv_smul_right k f g

/-- The corresponding generic associativity law, specialized to modules. -/
theorem conv_assoc {m n p : ℤ}
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n)
    (h : HomComplex.Cochain C A p) :
    cast (congrArg (HomComplex.Cochain C A) (add_assoc m n p))
        (conv (conv f g) h) =
      conv f (conv g h) := by
  exact Convolution.conv_assoc f g h

end CochainComplex
