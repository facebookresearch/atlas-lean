/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TwistingConvolutionLaws

/-!
# Source and coefficient transport of homogeneous convolution

For cochain maps ψ : C' → C and φ : A → B, transport a homogeneous cochain f
to φ ∘ f ∘ ψ. This gives an additive map in every integer degree, composes
contravariantly in C and covariantly in A, and commutes with the Hom differential.

For dg coalgebra and algebra maps, the same transport preserves the original
signed convolution. It therefore transports the degree-two curvature δτ + τ⋆τ.
If each source component is epic and each coefficient component is monic, the
transport is injective and reflects vanishing of this curvature.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex.HomComplex.Cochain

variable {V : Type u} [Category.{v} V] [Preadditive V]
  {C C' C'' A B B' : CochainComplex V ℤ} {n : ℤ}

/-- Precompose by ψ and postcompose by φ, retaining the original cochain degree. -/
def sourceTargetMap (ψ : C' ⟶ C) (φ : A ⟶ B) :
    Cochain C A n →+ Cochain C' B n := by
  exact
    { toFun := fun f => (ofHom ψ).comp (f.comp (ofHom φ) (add_zero n)) (zero_add n)
      map_zero' := by rw [HomComplex.Cochain.zero_comp, HomComplex.Cochain.comp_zero]
      map_add' := fun f g => by rw [HomComplex.Cochain.add_comp, HomComplex.Cochain.comp_add] }

@[simp]
theorem sourceTargetMap_apply (ψ : C' ⟶ C) (φ : A ⟶ B) (f : Cochain C A n) :
    sourceTargetMap ψ φ f =
      (ofHom ψ).comp (f.comp (ofHom φ) (add_zero n)) (zero_add n) := rfl

/-- Transport has the original component formula, with no additional degree sign. -/
@[simp]
theorem sourceTargetMap_v (ψ : C' ⟶ C) (φ : A ⟶ B) (f : Cochain C A n)
    (i j : ℤ) (hij : i + n = j) :
    (sourceTargetMap ψ φ f).v i j hij = ψ.f i ≫ f.v i j hij ≫ φ.f j := by
  simp only [sourceTargetMap_apply, zero_cochain_comp_v, comp_zero_cochain_v, ofHom_v]

/-- Identity source and coefficient maps induce the identity additive map. -/
@[simp]
theorem sourceTargetMap_id :
    sourceTargetMap (n := n) (𝟙 C) (𝟙 A) = AddMonoidHom.id (Cochain C A n) := by
  apply AddMonoidHom.ext
  intro f
  simp only [sourceTargetMap_apply, HomComplex.Cochain.id_comp,
    HomComplex.Cochain.comp_id, AddMonoidHom.id_apply]

/-- Two transports compose in the original source and coefficient directions. -/
theorem sourceTargetMap_comp (ψ₂ : C' ⟶ C) (φ₂ : A ⟶ B)
    (ψ₁ : C'' ⟶ C') (φ₁ : B ⟶ B') :
    (sourceTargetMap (n := n) ψ₁ φ₁).comp (sourceTargetMap ψ₂ φ₂) =
      sourceTargetMap (ψ₁ ≫ ψ₂) (φ₂ ≫ φ₁) := by
  apply AddMonoidHom.ext
  intro f
  simp only [AddMonoidHom.comp_apply, sourceTargetMap_apply, ofHom_comp,
    comp_assoc_of_first_is_zero_cochain, comp_assoc_of_second_is_zero_cochain]

/-- Transport commutes with the Hom differential in all integer degrees. -/
theorem sourceTargetMap_δ (ψ : C' ⟶ C) (φ : A ⟶ B) (f : Cochain C A n) (m : ℤ) :
    sourceTargetMap ψ φ (HomComplex.δ n m f) =
      HomComplex.δ n m (sourceTargetMap ψ φ f) := by
  simp only [sourceTargetMap_apply, HomComplex.δ_ofHom_comp, HomComplex.δ_comp_ofHom]

/-- Epic source components and monic coefficient components make transport injective. -/
theorem sourceTargetMap_injective (ψ : C' ⟶ C) (φ : A ⟶ B)
    [∀ i, Epi (ψ.f i)] [∀ j, Mono (φ.f j)] :
    Function.Injective (sourceTargetMap (n := n) ψ φ) := by
  intro f g h
  apply Cochain.ext
  intro i j hij
  have h' := congrArg (fun z => z.v i j hij) h
  simp only [sourceTargetMap_v] at h'
  exact (cancel_mono (φ.f j)).1 ((cancel_epi (ψ.f i)).1 h')

end CochainComplex.HomComplex.Cochain

namespace CochainComplex

open HomComplex.Cochain MonoidalCategory

variable {R : Type*} [CommRing R]
  {C C' A B : CochainComplex (ModuleCat R) ℤ}

variable [∀ (X₁ X₂ : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X₁ X₂]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
    GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
    GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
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

end CochainComplex
