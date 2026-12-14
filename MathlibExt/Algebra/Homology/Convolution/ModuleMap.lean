/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Convolution.Transport
public import MathlibExt.Algebra.Homology.Convolution.Module

/-!
# R-linear transport of raw twisting Hom complexes

The existing source-and-coefficient cochain map is R-linear. Genuine coalgebra and
algebra maps transport the actual raw curvature, hence a proved Maurer–Cartan
equation gives an R-linear map of the constructed twisting complexes. Its components
have the original cochain formula and retain identity and composition. Augmentation,
coaugmentation and a bundle of Maurer–Cartan data are unnecessary here.
-/

@[expose] public section
noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex

namespace CochainComplex.Convolution

open HomComplex.Cochain

variable {R : Type w} [CommRing R] {V : Type u} [Category.{v} V]
  [Preadditive V] [Linear R V]
variable {C C' C'' A B B' : CochainComplex V ℤ} {n : ℤ}

/-- The original additive source-and-target cochain map with its actual R-linear structure. -/
def sourceTargetMapLinear (ψ : C' ⟶ C) (φ : A ⟶ B) :
    Cochain C A n →ₗ[R] Cochain C' B n where
  toFun := sourceTargetMap ψ φ
  map_add' := (sourceTargetMap ψ φ).map_add
  map_smul' := by
    intro r f
    simp only [sourceTargetMap_apply, Cochain.smul_comp, Cochain.comp_smul]

@[simp]
theorem sourceTargetMapLinear_apply (ψ : C' ⟶ C) (φ : A ⟶ B) (f : Cochain C A n) :
    sourceTargetMapLinear ψ φ f = sourceTargetMap ψ φ f := rfl

/-- Identity source and coefficient maps give the identity R-linear map. -/
theorem sourceTargetMapLinear_id :
    sourceTargetMapLinear (n := n) (𝟙 C) (𝟙 A) = LinearMap.id := by
  apply LinearMap.ext
  intro f
  change sourceTargetMap (𝟙 C) (𝟙 A) f = f
  simp only [sourceTargetMap_id, AddMonoidHom.id_apply]

/-- The R-linear maps compose in the original contravariant/covariant directions. -/
theorem sourceTargetMapLinear_comp (ψ₂ : C' ⟶ C) (φ₂ : A ⟶ B)
    (ψ₁ : C'' ⟶ C') (φ₁ : B ⟶ B') :
    (sourceTargetMapLinear (n := n) ψ₁ φ₁).comp (sourceTargetMapLinear ψ₂ φ₂) =
      sourceTargetMapLinear (ψ₁ ≫ ψ₂) (φ₂ ≫ φ₁) := by
  apply LinearMap.ext
  intro f
  change sourceTargetMap ψ₁ φ₁ (sourceTargetMap ψ₂ φ₂ f) =
    sourceTargetMap (ψ₁ ≫ ψ₂) (φ₂ ≫ φ₁) f
  exact congrArg (fun F => F f) (sourceTargetMap_comp ψ₂ φ₂ ψ₁ φ₁)

end CochainComplex.Convolution

namespace CochainComplex.Convolution

open HomComplex.Cochain

variable {R : Type w} [CommRing R] {V : Type u} [Category.{v} V]
  [Preadditive V] [HasZeroObject V] [Linear R V]
  [MonoidalCategory V] [MonoidalPreadditive V] [MonoidalLinear R V]
variable {C C' C'' A B B' : CochainComplex V ℤ}
variable [∀ (X Y : GradedObject ℤ V), GradedObject.HasTensor X Y]
variable [∀ (X : V), PreservesColimit (Functor.empty.{0} V)
  ((curriedTensor V).obj X)]
variable [∀ (X : V), PreservesColimit (Functor.empty.{0} V)
  ((curriedTensor V).flip.obj X)]
variable [∀ (W X Y Z : GradedObject ℤ V),
  GradedObject.HasTensor₄ObjExt W X Y Z]
variable [∀ (X Y Z : GradedObject ℤ V),
  GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ (X Y Z : GradedObject ℤ V),
  GradedObject.HasGoodTensorTensor₂₃ X Y Z]
variable [ComonObj C] [ComonObj C'] [ComonObj C'']
variable [MonObj A] [MonObj B] [MonObj B']

theorem sourceTargetMap_rawMC (τ : HomComplex.Cochain C A 1)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0)
    (ψ : C' ⟶ C) [IsComonHom ψ] (φ : A ⟶ B) [IsMonHom φ] :
    HomComplex.δ 1 (1 + 1) (sourceTargetMap ψ φ τ) +
      conv (sourceTargetMap ψ φ τ) (sourceTargetMap ψ φ τ) = 0 := by
  rw [sourceTargetMap_curvature]
  simp only [hMC, map_zero]

-- The arbitrary-τ differential identity is the existing additive transport argument,
-- used internally to construct the new R-module complex map.
private theorem sourceTargetMap_rawD {n : ℤ} (τ : HomComplex.Cochain C A 1)
    (ψ : C' ⟶ C) [IsComonHom ψ] (φ : A ⟶ B) [IsMonHom φ]
    (f : HomComplex.Cochain C A n) :
    sourceTargetMap ψ φ (twistedDifferential τ f) =
      twistedDifferential (sourceTargetMap ψ φ τ) (sourceTargetMap ψ φ f) := by
  have hcast : ∀ {a b : ℤ} (e : a = b) (g : HomComplex.Cochain C A a),
      sourceTargetMap (n := b) ψ φ (cast (congrArg (HomComplex.Cochain C A) e) g) =
        cast (congrArg (HomComplex.Cochain C' B) e) (sourceTargetMap (n := a) ψ φ g) := by
    intro a b e g
    cases e
    rfl
  have hunit : ∀ (k : ℤˣ) (g : HomComplex.Cochain C A (n + 1)),
      sourceTargetMap ψ φ (k • g) = k • sourceTargetMap ψ φ g := by
    intro k g
    rcases Int.units_eq_one_or k with rfl | rfl
    · simp only [one_smul]
    · simp only [Units.neg_smul, one_smul, map_neg]
  unfold twistedDifferential
  rw [map_sub, map_add, sourceTargetMap_δ, hcast, sourceTargetMap_conv,
    hunit, sourceTargetMap_conv]

/-- The actual R-linear complex map associated to genuine source and coefficient maps.
The target MC equation is derived from the original raw curvature, not supplied separately. -/
def twistedHomComplexModuleMap (τ : HomComplex.Cochain C A 1)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0)
    (ψ : C' ⟶ C) [IsComonHom ψ] (φ : A ⟶ B) [IsMonHom φ] :
    twistedHomComplexModule τ hMC ⟶
      twistedHomComplexModule (sourceTargetMap ψ φ τ)
        (by exact sourceTargetMap_rawMC τ hMC ψ φ) where
  f n := ModuleCat.ofHom (sourceTargetMapLinear ψ φ (n := n))
  comm' := by
    intro i j hij
    have h : i + 1 = j := by simpa [ComplexShape.up_Rel] using hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change twistedDifferentialLinear (sourceTargetMap ψ φ τ) i j
        (sourceTargetMap ψ φ f) =
      sourceTargetMap (n := j) ψ φ (twistedDifferentialLinear τ i j f)
    simp only [twistedDifferentialLinear, dite_eq_left h]
    cases h
    exact (sourceTargetMap_rawD τ ψ φ f).symm

@[simp]
theorem twistedHomComplexModuleMap_f_apply (τ : HomComplex.Cochain C A 1)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0)
    (ψ : C' ⟶ C) [IsComonHom ψ] (φ : A ⟶ B) [IsMonHom φ]
    (n : ℤ) (f : HomComplex.Cochain C A n) :
    ((twistedHomComplexModuleMap τ hMC ψ φ).f n).hom f = sourceTargetMap ψ φ f := rfl

/-- The constructed identity transport has the actual identity R-module components. -/
theorem twistedHomComplexModuleMap_id_f (τ : HomComplex.Cochain C A 1)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0) (n : ℤ) :
    (twistedHomComplexModuleMap τ hMC (𝟙 C) (𝟙 A)).f n =
      𝟙 (ModuleCat.of R (HomComplex.Cochain C A n)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change sourceTargetMap (𝟙 C) (𝟙 A) f = f
  simp only [sourceTargetMap_id, AddMonoidHom.id_apply]

/-- Composition is retained by the actual components of the constructed R-module maps. -/
theorem twistedHomComplexModuleMap_comp_f (τ : HomComplex.Cochain C A 1)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0)
    (ψ₂ : C' ⟶ C) [IsComonHom ψ₂] (φ₂ : A ⟶ B) [IsMonHom φ₂]
    (ψ₁ : C'' ⟶ C') [IsComonHom ψ₁] (φ₁ : B ⟶ B') [IsMonHom φ₁] (n : ℤ) :
    ((twistedHomComplexModuleMap τ hMC ψ₂ φ₂) ≫
      (twistedHomComplexModuleMap (sourceTargetMap ψ₂ φ₂ τ)
        (by exact sourceTargetMap_rawMC τ hMC ψ₂ φ₂) ψ₁ φ₁)).f n =
      (twistedHomComplexModuleMap τ hMC (ψ₁ ≫ ψ₂) (φ₂ ≫ φ₁)).f n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  rw [HomologicalComplex.comp_f]
  change sourceTargetMap ψ₁ φ₁ (sourceTargetMap ψ₂ φ₂ f) =
    sourceTargetMap (ψ₁ ≫ ψ₂) (φ₂ ≫ φ₁) f
  exact congrArg (fun F => F f) (sourceTargetMap_comp ψ₂ φ₂ ψ₁ φ₁)

end CochainComplex.Convolution
