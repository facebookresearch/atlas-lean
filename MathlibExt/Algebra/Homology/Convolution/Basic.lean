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

public import MathlibExt.Algebra.Homology.TensorCochainLinear
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Comon_

/-!
# Native convolution in a preadditive monoidal category

The original coproduct, homogeneous tensor and multiplication define
convolution in any preadditive monoidal category with the stated native
cochain tensor structure. R-linearity is obtained when the category and its
tensor are R-linear. No realization of the coefficient category as modules
is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w

namespace CochainComplex.Convolution

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V]
  [MonoidalCategory V] [MonoidalPreadditive V]
  {C A : CochainComplex V ℤ}
  [∀ (X Y : GradedObject ℤ V), GradedObject.HasTensor X Y]
  [∀ (X : V), PreservesColimit (Functor.empty.{0} V) ((curriedTensor V).obj X)]
  [∀ (X : V), PreservesColimit (Functor.empty.{0} V) ((curriedTensor V).flip.obj X)]
  [∀ (W X Y Z : GradedObject ℤ V), GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ (X Y Z : GradedObject ℤ V), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject ℤ V), GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [MonObj A] [ComonObj C]
  {B : CochainComplex V ℤ} [MonObj B]
  {C' : CochainComplex V ℤ} [ComonObj C']

/-- Graded convolution of homogeneous cochains.

For a cochain comonoid C and monoid A, define f⋆g as the degree-zero coproduct Δ_C followed by
HomComplex.Cochain.tensor(f,g) and the degree-zero multiplication μ_A. Its degree is m+n
for f of degree m and g of degree n. -/
noncomputable def conv {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) : HomComplex.Cochain C A (m + n) :=
  ((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
    (HomComplex.Cochain.tensor f g) (zero_add (m + n))).comp
    (HomComplex.Cochain.ofHom (MonObj.mul (X := A))) (add_zero (m + n))

/-- Vanishing convolution with a zero left cochain.

For a cochain comonoid C, monoid A and any homogeneous g, 0⋆g=0 in the sum of the two degrees. -/
lemma conv_zero_left {m n : ℤ} (g : HomComplex.Cochain C A n) :
    conv (0 : HomComplex.Cochain C A m) g = 0 := by
  unfold conv
  rw [HomComplex.Cochain.tensor_zero_left, HomComplex.Cochain.comp_zero,
    HomComplex.Cochain.zero_comp]

/-- Vanishing convolution with a zero right cochain.

For a cochain comonoid C, monoid A and any homogeneous f, f⋆0=0 in the sum of the two degrees. -/
lemma conv_zero_right {m n : ℤ} (f : HomComplex.Cochain C A m) :
    conv f (0 : HomComplex.Cochain C A n) = 0 := by
  unfold conv
  rw [HomComplex.Cochain.tensor_zero_right, HomComplex.Cochain.comp_zero,
    HomComplex.Cochain.zero_comp]

/-- Monoid-morphism naturality of convolution.

For a monoid morphism φ : A → B and homogeneous f,g : C → A, postcomposing f⋆g with φ equals
the convolution of f followed by φ and g followed by φ. All cochain degrees m,n and m+n are
retained. -/
theorem conv_postcomp {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) (φ : A ⟶ B) [IsMonHom φ] :
    (conv f g).comp (HomComplex.Cochain.ofHom φ) (add_zero (m + n)) =
      conv (f.comp (HomComplex.Cochain.ofHom φ) (add_zero m))
        (g.comp (HomComplex.Cochain.ofHom φ) (add_zero n)) := by
  have hmul : MonObj.mul (X := A) ≫ φ =
      HomologicalComplex.tensorHom φ φ ≫ MonObj.mul (X := B) :=
    IsMonHom.mul_hom φ
  have hmul_ofHom :
      (HomComplex.Cochain.ofHom (MonObj.mul (X := A))).comp
        (HomComplex.Cochain.ofHom φ) (zero_add 0) =
      (HomComplex.Cochain.ofHom (HomologicalComplex.tensorHom φ φ)).comp
        (HomComplex.Cochain.ofHom (MonObj.mul (X := B))) (zero_add 0) := by
    have hOf := congrArg HomComplex.Cochain.ofHom hmul
    rw [HomComplex.Cochain.ofHom_comp] at hOf
    rw [HomComplex.Cochain.ofHom_comp] at hOf
    exact hOf
  unfold conv
  simp only [HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
    HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain]
  rw [hmul_ofHom]
  rw [← HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain]
  rw [HomComplex.Cochain.tensor_comp_ofHom_tensorHom]

/-- Comonoid-morphism naturality of convolution.

For a comonoid morphism ψ : C' → C and homogeneous f,g : C → A, precomposing f⋆g with ψ equals
the convolution of ψ followed by f and ψ followed by g. -/
theorem conv_precomp {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) (ψ : C' ⟶ C) [IsComonHom ψ] :
    (HomComplex.Cochain.ofHom ψ).comp (conv f g) (zero_add (m + n)) =
      conv ((HomComplex.Cochain.ofHom ψ).comp f (zero_add m))
        ((HomComplex.Cochain.ofHom ψ).comp g (zero_add n)) := by
  have hcomul : ψ ≫ ComonObj.comul (X := C) =
      ComonObj.comul (X := C') ≫ HomologicalComplex.tensorHom ψ ψ :=
    IsComonHom.hom_comul ψ
  have hcomul_ofHom :
      (HomComplex.Cochain.ofHom ψ).comp
        (HomComplex.Cochain.ofHom (ComonObj.comul (X := C))) (zero_add 0) =
      (HomComplex.Cochain.ofHom (ComonObj.comul (X := C'))).comp
        (HomComplex.Cochain.ofHom (HomologicalComplex.tensorHom ψ ψ))
        (zero_add 0) := by
    have hOf := congrArg HomComplex.Cochain.ofHom hcomul
    rw [HomComplex.Cochain.ofHom_comp] at hOf
    rw [HomComplex.Cochain.ofHom_comp] at hOf
    exact hOf
  unfold conv
  simp only [HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain]
  rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain]
  rw [hcomul_ofHom]
  rw [HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain]
  rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain
    (HomComplex.Cochain.ofHom (HomologicalComplex.tensorHom ψ ψ))]
  rw [HomComplex.Cochain.ofHom_tensorHom_comp_tensor]

section Linear

variable {R : Type w} [CommRing R] [Linear R V] [MonoidalLinear R V]

/-- The generic native convolution is R-linear in its first cochain. -/
theorem conv_smul_left_R {m n : ℤ} (r : R)
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    conv (r • f) g = r • conv f g := by
  unfold conv
  rw [HomComplex.Cochain.tensor_smul_left, HomComplex.Cochain.comp_smul,
    HomComplex.Cochain.smul_comp]

/-- The generic native convolution is R-linear in its second cochain. -/
theorem conv_smul_right_R {m n : ℤ} (r : R)
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    conv f (r • g) = r • conv f g := by
  unfold conv
  rw [HomComplex.Cochain.tensor_smul_right, HomComplex.Cochain.comp_smul,
    HomComplex.Cochain.smul_comp]

end Linear

end CochainComplex.Convolution
