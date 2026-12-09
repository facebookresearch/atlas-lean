/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedTensor.ExtendCoefficients
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Integer tensor homology of nonnegative chain complexes

Extend a nonnegative chain complex by degree negation and tensor it with a
module in degree zero. Its degree -n homology is the degree-n homology of
the coefficientwise tensor complex. Both the complex and coefficient maps
remain actual maps. Homotopic complex maps give the same tensor-homology
map, with no flatness premise on the coefficient module.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

/-- The actual integer tensor and the coefficient chain complex have the same
homology in the corresponding degrees, for arbitrary coefficients. -/
def chainTensorHomologyIso (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (N : ModuleCat.{u} R) (n : ℕ) :
    (K.extend ComplexShape.embeddingDownNat ⊗
      (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N).homology
        (-(n : ℤ)) ≅ ((coefficientComplexFamily (ComplexShape.down ℕ) K).obj N).homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) (-(n : ℤ))).mapIso
      (tensorSingleIso (K.extend ComplexShape.embeddingDownNat) N) ≪≫
    coefficientExtendHomologyIso ComplexShape.embeddingDownNat K N n (-(n : ℤ)) rfl

/-- The comparison retains the actual tensor-single and extension-homology maps. -/
theorem chainTensorHomologyIso_hom (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (N : ModuleCat.{u} R) (n : ℕ) :
    (chainTensorHomologyIso K N n).hom =
      HomologicalComplex.homologyMap
          (tensorSingleIso (K.extend ComplexShape.embeddingDownNat) N).hom (-(n : ℤ)) ≫
        (coefficientExtendHomologyIso ComplexShape.embeddingDownNat K N
          n (-(n : ℤ)) rfl).hom := rfl

/-- Naturality in the coefficient module, as an isomorphism of complete homology functors. -/
def chainTensorHomologyNatIso (K : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0 ⋙
        (curriedTensor (Complex R)).obj (K.extend ComplexShape.embeddingDownNat) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) (-(n : ℤ)) ≅
      coefficientComplexFamily (ComplexShape.down ℕ) K ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) n :=
  Functor.isoWhiskerRight (tensorSingleNatIso (K.extend ComplexShape.embeddingDownNat))
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) (-(n : ℤ))) ≪≫
    coefficientExtendHomologyNatIso K n

/-- The natural comparison has the original actual component. -/
@[simp]
theorem chainTensorHomologyNatIso_hom_app (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (N : ModuleCat.{u} R) (n : ℕ) :
    (chainTensorHomologyNatIso K n).hom.app N = (chainTensorHomologyIso K N n).hom := rfl

/-- Arbitrary coefficient maps retain their actual left tensor map on homology. -/
@[reassoc]
theorem chainTensorHomologyIso_coefficient_naturality
    (K : ChainComplex (ModuleCat.{u} R) ℕ) {N N' : ModuleCat.{u} R}
    (g : N ⟶ N') (n : ℕ) :
    HomologicalComplex.homologyMap
        (K.extend ComplexShape.embeddingDownNat ◁
          (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).map g)
        (-(n : ℤ)) ≫ (chainTensorHomologyIso K N' n).hom =
      (chainTensorHomologyIso K N n).hom ≫
        HomologicalComplex.homologyMap ((coefficientComplexFamily (ComplexShape.down ℕ) K).map g)
          n :=
  (chainTensorHomologyNatIso K n).hom.naturality g

/-- Complex maps retain their actual right tensor map on homology. -/
@[reassoc]
theorem chainTensorHomologyIso_complex_naturality
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L)
    (N : ModuleCat.{u} R) (n : ℕ) :
    HomologicalComplex.homologyMap
        (HomologicalComplex.extendMap f ComplexShape.embeddingDownNat ▷
          (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N)
        (-(n : ℤ)) ≫ (chainTensorHomologyIso L N n).hom =
      (chainTensorHomologyIso K N n).hom ≫ HomologicalComplex.homologyMap
        ((((curriedTensor (ModuleCat.{u} R)).flip.obj N).mapHomologicalComplex
          (ComplexShape.down ℕ)).map f) n := by
  have hs := tensorSingleIso_hom_naturality
    (HomologicalComplex.extendMap f ComplexShape.embeddingDownNat) (𝟙 N)
  have hs' :
      (HomologicalComplex.extendMap f ComplexShape.embeddingDownNat ▷
          (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N) ≫
        (tensorSingleIso (L.extend ComplexShape.embeddingDownNat) N).hom =
      (tensorSingleIso (K.extend ComplexShape.embeddingDownNat) N).hom ≫
        (coefficientCochainFunctor N).map
          (HomologicalComplex.extendMap f ComplexShape.embeddingDownNat) := by
    simpa only [Functor.map_id, NatTrans.mapHomologicalComplex_id, NatTrans.id_app,
      coefficientCochainMap, Category.comp_id, tensorHom_id] using hs
  rw [chainTensorHomologyIso_hom, chainTensorHomologyIso_hom, ← Category.assoc,
    ← HomologicalComplex.homologyMap_comp, hs', HomologicalComplex.homologyMap_comp,
    Category.assoc, coefficientExtendHomologyIso_complex_naturality, ← Category.assoc]

/-- Both arguments may change simultaneously; the comparison retains the actual tensor map. -/
@[reassoc]
theorem chainTensorHomologyIso_mixed_naturality
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L)
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') (n : ℕ) :
    HomologicalComplex.homologyMap
        (HomologicalComplex.extendMap f ComplexShape.embeddingDownNat ⊗ₘ
          (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).map g)
        (-(n : ℤ)) ≫ (chainTensorHomologyIso L N' n).hom =
      (chainTensorHomologyIso K N n).hom ≫ HomologicalComplex.homologyMap
        (((((curriedTensor (ModuleCat.{u} R)).flip.obj N).mapHomologicalComplex
          (ComplexShape.down ℕ)).map f) ≫
          (coefficientComplexFamily (ComplexShape.down ℕ) L).map g) n := by
  rw [tensorHom_def, HomologicalComplex.homologyMap_comp, Category.assoc,
    chainTensorHomologyIso_coefficient_naturality, ← Category.assoc,
    chainTensorHomologyIso_complex_naturality, Category.assoc,
    HomologicalComplex.homologyMap_comp]

/-- A homotopy between actual chain maps gives equal integer tensor-homology maps,
including for a nonflat coefficient module. -/
theorem chainTensorHomologyMap_eq_of_homotopy
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} {f g : K ⟶ L} (h : Homotopy f g)
    (N : ModuleCat.{u} R) (n : ℕ) :
    HomologicalComplex.homologyMap
        (HomologicalComplex.extendMap f ComplexShape.embeddingDownNat ▷
          (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N)
        (-(n : ℤ)) =
      HomologicalComplex.homologyMap
        (HomologicalComplex.extendMap g ComplexShape.embeddingDownNat ▷
          (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N)
        (-(n : ℤ)) := by
  apply (cancel_mono (chainTensorHomologyIso L N n).hom).mp
  rw [chainTensorHomologyIso_complex_naturality, chainTensorHomologyIso_complex_naturality]
  rw [(((curriedTensor (ModuleCat.{u} R)).flip.obj N).mapHomotopy h).homologyMap_eq n]

end ModuleCat.DerivedTensor
