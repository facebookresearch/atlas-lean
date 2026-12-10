/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedTensor.TensorSingle
public import MathlibExt.Algebra.Homology.Embedding.MapExtendCoefficients
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Coefficient tensor homology and extension by zero

Tensor coefficients commute with extension by zero as actual complexes.
Native extension homology is applied to the coefficient complex after
tensoring. Thus the coefficient module need not be flat and tensoring need
not preserve the homology of the original complex.

The comparison is natural in the coefficient module and in maps of the
original complex. For the degree-negation embedding, it identifies the
integer degree `-n` with the nonnegative homological degree `n` for every n.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u w w'

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}

/-- Apply the coefficient tensor after extending, or before extending,
through the actual mapped-extension comparison. -/
def coefficientExtendIso (e : c.Embedding c')
    (K : HomologicalComplex (ModuleCat.{u} R) c) (N : ModuleCat.{u} R) :
    (coefficientComplexFamily c' (K.extend e)).obj N ≅
      ((coefficientComplexFamily c K).obj N).extend e :=
  ((((curriedTensor (ModuleCat.{u} R)).flip.obj N).mapHomologicalComplexExtendIso e).app K).symm

/-- The coefficient map is retained on both sides of the actual extension comparison. -/
@[reassoc]
theorem coefficientExtendIso_coefficient_naturality (e : c.Embedding c')
    (K : HomologicalComplex (ModuleCat.{u} R) c)
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    (coefficientComplexFamily c' (K.extend e)).map g ≫
        (coefficientExtendIso e K N').hom =
      (coefficientExtendIso e K N).hom ≫
        HomologicalComplex.extendMap ((coefficientComplexFamily c K).map g) e :=
  CategoryTheory.Functor.mapHomologicalComplexExtendIso_inv_natTrans
    ((curriedTensor (ModuleCat.{u} R)).flip.map g) e K

/-- Actual maps of the original complex commute with coefficient extension. -/
@[reassoc]
theorem coefficientExtendIso_complex_naturality (e : c.Embedding c')
    {K L : HomologicalComplex (ModuleCat.{u} R) c} (f : K ⟶ L)
    (N : ModuleCat.{u} R) :
    (((curriedTensor (ModuleCat.{u} R)).flip.obj N).mapHomologicalComplex c').map
        (HomologicalComplex.extendMap f e) ≫ (coefficientExtendIso e L N).hom =
      (coefficientExtendIso e K N).hom ≫ HomologicalComplex.extendMap
        ((((curriedTensor (ModuleCat.{u} R)).flip.obj N).mapHomologicalComplex c).map f) e :=
  (((curriedTensor (ModuleCat.{u} R)).flip.obj N).mapHomologicalComplexExtendIso e).inv.naturality f

/-- Inverse coefficient naturality follows from the same actual complex isomorphism. -/
@[reassoc]
theorem coefficientExtendIso_inv_coefficient_naturality (e : c.Embedding c')
    (K : HomologicalComplex (ModuleCat.{u} R) c)
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    HomologicalComplex.extendMap ((coefficientComplexFamily c K).map g) e ≫
        (coefficientExtendIso e K N').inv =
      (coefficientExtendIso e K N).inv ≫ (coefficientComplexFamily c' (K.extend e)).map g :=
  CategoryTheory.Functor.mapHomologicalComplexExtendIso_hom_natTrans
    ((curriedTensor (ModuleCat.{u} R)).flip.map g) e K

/-- The full coefficient functors commute with extension by zero. -/
def coefficientExtendNatIso (e : c.Embedding c')
    (K : HomologicalComplex (ModuleCat.{u} R) c) :
    coefficientComplexFamily c' (K.extend e) ≅
      coefficientComplexFamily c K ⋙ e.extendFunctor (ModuleCat.{u} R) :=
  NatIso.ofComponents (fun N => coefficientExtendIso e K N)
    (fun {_ _} g => coefficientExtendIso_coefficient_naturality e K g)

/-- The functor comparison evaluates to the original actual complex comparison. -/
@[simp]
theorem coefficientExtendNatIso_hom_app (e : c.Embedding c')
    (K : HomologicalComplex (ModuleCat.{u} R) c) (N : ModuleCat.{u} R) :
    (coefficientExtendNatIso e K).hom.app N = (coefficientExtendIso e K N).hom := rfl

/-- Native extension homology is applied to the already tensor-applied complex.
No coefficient flatness or preservation of homology by tensoring is required. -/
def coefficientExtendHomologyIso (e : c.Embedding c')
    (K : HomologicalComplex (ModuleCat.{u} R) c) (N : ModuleCat.{u} R)
    (i : ι) (i' : ι') (hi : e.f i = i') :
    ((coefficientComplexFamily c' (K.extend e)).obj N).homology i' ≅
      ((coefficientComplexFamily c K).obj N).homology i :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) c' i').mapIso
      (coefficientExtendIso e K N) ≪≫
    ((coefficientComplexFamily c K).obj N).extendHomologyIso e hi

/-- The homology comparison is the image of the actual complex comparison followed
by the native retained-degree extension comparison. -/
theorem coefficientExtendHomologyIso_hom (e : c.Embedding c')
    (K : HomologicalComplex (ModuleCat.{u} R) c) (N : ModuleCat.{u} R)
    (i : ι) (i' : ι') (hi : e.f i = i') :
    (coefficientExtendHomologyIso e K N i i' hi).hom =
      HomologicalComplex.homologyMap (coefficientExtendIso e K N).hom i' ≫
        (((coefficientComplexFamily c K).obj N).extendHomologyIso e hi).hom := rfl

/-- The inverse homology comparison retains both native maps in reverse order. -/
theorem coefficientExtendHomologyIso_inv (e : c.Embedding c')
    (K : HomologicalComplex (ModuleCat.{u} R) c) (N : ModuleCat.{u} R)
    (i : ι) (i' : ι') (hi : e.f i = i') :
    (coefficientExtendHomologyIso e K N i i' hi).inv =
      (((coefficientComplexFamily c K).obj N).extendHomologyIso e hi).inv ≫
        HomologicalComplex.homologyMap (coefficientExtendIso e K N).inv i' := rfl

/-- Arbitrary coefficient-module maps commute with the retained-degree homology comparison. -/
@[reassoc]
theorem coefficientExtendHomologyIso_coefficient_naturality (e : c.Embedding c')
    (K : HomologicalComplex (ModuleCat.{u} R) c)
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') (i : ι) (i' : ι') (hi : e.f i = i') :
    HomologicalComplex.homologyMap ((coefficientComplexFamily c' (K.extend e)).map g) i' ≫
        (coefficientExtendHomologyIso e K N' i i' hi).hom =
      (coefficientExtendHomologyIso e K N i i' hi).hom ≫
        HomologicalComplex.homologyMap ((coefficientComplexFamily c K).map g) i := by
  rw [coefficientExtendHomologyIso_hom, coefficientExtendHomologyIso_hom,
    ← Category.assoc, ← HomologicalComplex.homologyMap_comp,
    coefficientExtendIso_coefficient_naturality, HomologicalComplex.homologyMap_comp,
    Category.assoc, HomologicalComplex.extendHomologyIso_hom_naturality,
    ← Category.assoc]

/-- Maps of the original complex commute with retained-degree coefficient homology. -/
@[reassoc]
theorem coefficientExtendHomologyIso_complex_naturality (e : c.Embedding c')
    {K L : HomologicalComplex (ModuleCat.{u} R) c} (f : K ⟶ L) (N : ModuleCat.{u} R)
    (i : ι) (i' : ι') (hi : e.f i = i') :
    HomologicalComplex.homologyMap
        ((((curriedTensor (ModuleCat.{u} R)).flip.obj N).mapHomologicalComplex c').map
          (HomologicalComplex.extendMap f e)) i' ≫
        (coefficientExtendHomologyIso e L N i i' hi).hom =
      (coefficientExtendHomologyIso e K N i i' hi).hom ≫
        HomologicalComplex.homologyMap
          ((((curriedTensor (ModuleCat.{u} R)).flip.obj N).mapHomologicalComplex c).map f) i := by
  rw [coefficientExtendHomologyIso_hom, coefficientExtendHomologyIso_hom,
    ← Category.assoc, ← HomologicalComplex.homologyMap_comp,
    coefficientExtendIso_complex_naturality, HomologicalComplex.homologyMap_comp,
    Category.assoc, HomologicalComplex.extendHomologyIso_hom_naturality,
    ← Category.assoc]

/-- Retained-degree coefficient homology is naturally isomorphic as a complete functor. -/
def coefficientExtendHomologyFamilyIso (e : c.Embedding c')
    (K : HomologicalComplex (ModuleCat.{u} R) c) (i : ι) (i' : ι') (hi : e.f i = i') :
    coefficientComplexFamily c' (K.extend e) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} R) c' i' ≅
      coefficientComplexFamily c K ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} R) c i :=
  NatIso.ofComponents (fun N => coefficientExtendHomologyIso e K N i i' hi)
    (fun {_ _} g => coefficientExtendHomologyIso_coefficient_naturality e K g i i' hi)

/-- Inverse homology naturality follows from the complete coefficient functor comparison. -/
@[reassoc]
theorem coefficientExtendHomologyIso_inv_coefficient_naturality (e : c.Embedding c')
    (K : HomologicalComplex (ModuleCat.{u} R) c)
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') (i : ι) (i' : ι') (hi : e.f i = i') :
    HomologicalComplex.homologyMap ((coefficientComplexFamily c K).map g) i ≫
        (coefficientExtendHomologyIso e K N' i i' hi).inv =
      (coefficientExtendHomologyIso e K N i i' hi).inv ≫
        HomologicalComplex.homologyMap ((coefficientComplexFamily c' (K.extend e)).map g) i' :=
  (coefficientExtendHomologyFamilyIso e K i i' hi).inv.naturality g

/-- In every degree n, coefficient homology of the degree-negation extension
identifies integer degree -n with homological degree n. -/
abbrev coefficientExtendHomologyNatIso (K : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    coefficientComplexFamily (ComplexShape.up ℤ) (K.extend ComplexShape.embeddingDownNat) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) (-(n : ℤ)) ≅
      coefficientComplexFamily (ComplexShape.down ℕ) K ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) n :=
  coefficientExtendHomologyFamilyIso ComplexShape.embeddingDownNat K n (-(n : ℤ)) rfl

end ModuleCat.DerivedTensor
