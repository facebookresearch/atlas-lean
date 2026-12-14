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

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.ComplexShapeSigns
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import MathlibExt.Algebra.Homology.TensorCochainCoherence
public import MathlibExt.Algebra.Homology.Convolution.Basic

/-!
# Graded convolution and augmented twisting cochains

Let R be commutative and C,A cochain complexes of R-modules indexed by ℤ. A degree-m cochain
is a family f_i : C_i → A_{i+m}. Its Hom differential has component f_i ≫ d_A + (−1)^{m+1} d_C
≫ f_{i+1}. For degree-m and degree-n cochains f,g, their tensor product acts on source degrees
i,j by (−1)^{ni}(f_i ⊗ g_j), with total degree m+n.

With C a comonoid and A a monoid in the cochain tensor category, define f⋆g = Δ_C followed by
f⊗g and then μ_A. The stated graded coproduct, empty-colimit preservation and iterated tensor
coherence hypotheses provide these maps. Convolution preserves the two zero laws and commutes
with monoid postcomposition and comonoid precomposition.

An augmented twisting cochain consists of τ of degree one, a comonoid coaugmentation η : I →
C, a monoid augmentation ε : A → I, the equations τ∘η=0 and ε∘τ=0, and δτ+τ⋆τ=0 in degree 1+1.
The unit comonoid in the coaugmentation field is the canonical tensor-unit structure.

Reference: J.-L. Loday and B. Vallette, Algebraic Operads, Grundlehren 346, Springer, 2012,
https://doi.org/10.1007/978-3-642-30362-3.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {C A : CochainComplex (ModuleCat R) ℤ}

variable [∀ (X₁ X₂ : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X₁ X₂]

variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
variable [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

variable [MonObj A] [ComonObj C]

variable {B : CochainComplex (ModuleCat R) ℤ} [MonObj B]
variable {C' : CochainComplex (ModuleCat R) ℤ} [ComonObj C']

/-- The ModuleCat specialization of the generic native convolution. -/
noncomputable def conv {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) : HomComplex.Cochain C A (m + n) :=
  Convolution.conv f g

/-- The corresponding generic convolution law, specialized to modules. -/
lemma conv_zero_left {m n : ℤ} (g : HomComplex.Cochain C A n) :
    conv (0 : HomComplex.Cochain C A m) g = 0 := by
  exact Convolution.conv_zero_left g

/-- The corresponding generic convolution law, specialized to modules. -/
lemma conv_zero_right {m n : ℤ} (f : HomComplex.Cochain C A m) :
    conv f (0 : HomComplex.Cochain C A n) = 0 := by
  exact Convolution.conv_zero_right f

/-- The corresponding generic convolution law, specialized to modules. -/
theorem conv_postcomp {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) (φ : A ⟶ B) [IsMonHom φ] :
    (conv f g).comp (HomComplex.Cochain.ofHom φ) (add_zero (m + n)) =
      conv (f.comp (HomComplex.Cochain.ofHom φ) (add_zero m))
        (g.comp (HomComplex.Cochain.ofHom φ) (add_zero n)) := by
  exact Convolution.conv_postcomp f g φ

/-- The corresponding generic convolution law, specialized to modules. -/
theorem conv_precomp {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) (ψ : C' ⟶ C) [IsComonHom ψ] :
    (HomComplex.Cochain.ofHom ψ).comp (conv f g) (zero_add (m + n)) =
      conv ((HomComplex.Cochain.ofHom ψ).comp f (zero_add m))
        ((HomComplex.Cochain.ofHom ψ).comp g (zero_add n)) := by
  exact Convolution.conv_precomp f g ψ

/-- Augmented twisting cochain in cohomological degree one.

For a cochain comonoid C and monoid A over R, assume the stated graded tensor coproducts,
iterated-tensor coherence and preservation of the initial colimit in both tensor variables.
Specify a degree-one cochain τ, comonoid coaugmentation η : I → C and monoid augmentation
ε : A → I. Require τ∘η=0, ε∘τ=0 and δτ+τ⋆τ=0 in degree 1+1. -/
structure TwistingCochain where
  /-- Underlying degree-one homogeneous twisting cochain.

The underlying family has components τ_i : C_i → A_{i+1} for every integer i. Its differential
is constrained by the Maurer–Cartan field. -/
  tau : HomComplex.Cochain C A 1
  /-- Source coaugmentation of a twisting cochain.

The map η : I → C is a degree-zero chain morphism; the coaug_isComonHom field makes it a
comonoid map from the canonical unit comonoid. -/
  coaug : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C
  /-- Target augmentation of a twisting cochain.

The map ε : A → I is a degree-zero chain morphism; the aug_isMonHom field makes it a monoid
map to the tensor-unit monoid. -/
  aug : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ)
  /-- Comonoid compatibility of the twisting coaugmentation.

Require η : I → C to preserve counit and coproduct, with the canonical ComonObj.instTensorUnit
structure on I. -/
  coaug_isComonHom : letI := ComonObj.instTensorUnit (CochainComplex (ModuleCat R) ℤ)
    ; IsComonHom coaug
  /-- Monoid compatibility of the twisting augmentation.

Require ε : A → I to preserve the monoid unit and multiplication. -/
  aug_isMonHom : IsMonHom aug
  /-- Vanishing of the twisting cochain on the coaugmentation.

The composite of the degree-zero coaugmentation η with the degree-one cochain τ is zero, as a
cochain of degree 0+1. -/
  coaug_vanish : (HomComplex.Cochain.ofHom coaug).comp tau (zero_add 1) = 0
  /-- Vanishing of the augmented twisting cochain.

The degree-one cochain τ followed by the degree-zero augmentation ε is zero, as a cochain of
degree 1+0. -/
  aug_vanish : tau.comp (HomComplex.Cochain.ofHom aug) (add_zero 1) = 0
  /-- Maurer–Cartan identity in cohomological degree two.

The degree-one twisting cochain satisfies HomComplex.δ 1 (1+1) τ + conv τ τ = 0. Both terms
have degree 1+1 with the stated Hom and Koszul sign conventions. -/
  maurer_cartan : HomComplex.δ 1 (1 + 1) tau + conv tau tau = 0

/-- Bundled comonoid coaugmentation of a twisting cochain.

The map τ.coaug and its comonoid-preservation field define a morphism from the canonical
tensor-unit comonoid to the comonoid C. -/
def TwistingCochain.coaugHom (τ : TwistingCochain (R := R) (C := C) (A := A)) :
    Comon.trivial _ ⟶ Comon.mk C :=
  letI := ComonObj.instTensorUnit (CochainComplex (ModuleCat R) ℤ)
  { hom := τ.coaug, isComonHom_hom := τ.coaug_isComonHom }

/-- Bundled monoid augmentation of a twisting cochain.

The map τ.aug and its monoid-preservation field define a morphism from the monoid A to the
canonical tensor-unit monoid. -/
def TwistingCochain.augHom (τ : TwistingCochain (R := R) (C := C) (A := A)) :
    Mon.mk A ⟶ Mon.trivial _ :=
  { hom := τ.aug, isMonHom_hom := τ.aug_isMonHom }

/-- Underlying map of the bundled twisting coaugmentation.

The hom of τ.coaugHom is exactly τ.coaug : I → C. -/
@[simp]
lemma TwistingCochain.coaugHom_hom (τ : TwistingCochain (R := R) (C := C) (A := A)) :
    (τ.coaugHom).hom = τ.coaug := by
  unfold TwistingCochain.coaugHom
  rfl

/-- Underlying map of the bundled twisting augmentation.

The hom of τ.augHom is exactly τ.aug : A → I. -/
@[simp]
lemma TwistingCochain.augHom_hom (τ : TwistingCochain (R := R) (C := C) (A := A)) :
    (τ.augHom).hom = τ.aug := rfl

end CochainComplex
