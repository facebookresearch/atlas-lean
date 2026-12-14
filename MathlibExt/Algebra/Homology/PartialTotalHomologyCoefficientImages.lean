/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalCoefficientComparison
public import MathlibExt.Algebra.Homology.PartialTotalFiniteImageNaturality
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images

/-!
# Coefficient comparisons of the original finite homology images

The coefficient comparison of a finite partial total commutes with its original
inclusion into the full total. Native homology preservation therefore transports
the actual homology square. Exact coefficients then preserve its image, giving
coordinates for the finite homology-filtration term with its original inclusion.
The total, partial total, homology maps and image projections are unchanged.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v u' v' w w'

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (e : c.Embedding c') [e.IsTruncGE]

/-- The original stupid-truncation inclusion is carried by the coefficient comparison. -/
theorem mapStupidTruncIso_hom_inclusion (K : HomologicalComplex C c') :
    (F.mapHomologicalComplex c').map (K.ιStupidTrunc e) =
      (mapStupidTruncIso F e K).hom ≫ ((F.mapHomologicalComplex c').obj K).ιStupidTrunc e := by
  classical
  apply HomologicalComplex.hom_ext
  intro i'
  change F.map ((K.ιStupidTrunc e).f i') =
    (mapStupidTruncIso F e K).hom.f i' ≫
      (((F.mapHomologicalComplex c').obj K).ιStupidTrunc e).f i'
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi
    change F.map (K.ιStupidTruncf e (e.f i)) =
      (mapStupidTruncIso F e K).hom.f (e.f i) ≫
        ((F.mapHomologicalComplex c').obj K).ιStupidTruncf e (e.f i)
    rw [K.ιStupidTruncf_eq e i, ((F.mapHomologicalComplex c').obj K).ιStupidTruncf_eq e i]
    simpa only [stupidTruncXIso_rfl] using
      (mapStupidTruncIso_hom_f_comp_stupidTruncXIso F e K (i := i) rfl).symm
  · have hK := K.isZero_stupidTrunc_X e i' (fun i h ↦ hi ⟨i, h⟩)
    have hF : IsZero (F.obj ((K.stupidTrunc e).X i')) := by
      rw [IsZero.iff_id_eq_zero, ← F.map_id]
      rw [hK.eq_of_src (𝟙 _) 0, F.map_zero]
    exact hF.eq_of_src _ _

end HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- Coefficient transport preserves the original finite partial-total inclusion. -/
@[reassoc]
theorem mapPartialTotalIso_hom_toTotal (p : ℕ) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (K.partialTotalι p) ≫
        (mapTotalIsoOfHasTotal F (ComplexShape.down ℕ) K).hom =
      (mapPartialTotalIso F K p).hom ≫ (mapBicomplex F K).partialTotalι p := by
  let G := F.mapHomologicalComplex (ComplexShape.down ℕ)
  let e := ComplexShape.embeddingDownNatInitialSegment p
  change G.map (total.map (K.ιStupidTrunc e) (ComplexShape.down ℕ)) ≫
      (mapTotalIsoOfHasTotal F (ComplexShape.down ℕ) K).hom =
    ((mapTotalIsoOfHasTotal F (ComplexShape.down ℕ) (K.firstStupidTrunc p)).hom ≫
      total.map (HomologicalComplex.mapStupidTruncIso G e K).hom (ComplexShape.down ℕ)) ≫
        total.map ((mapBicomplex F K).ιStupidTrunc e) (ComplexShape.down ℕ)
  rw [mapTotalIsoOfHasTotal_hom_naturality F (ComplexShape.down ℕ)
    (K.firstStupidTrunc p) K (K.ιStupidTrunc e), Category.assoc, ← total.map_comp,
    ← HomologicalComplex.mapStupidTruncIso_hom_inclusion G e K]

section Homology

variable [F.PreservesHomology]

/-- Coefficients on original partial-total homology, through the native homology
comparison and the actual coefficient comparison of the finite complex. -/
def mapPartialTotalHomologyIso (n p : ℕ) :
    F.obj ((K.partialTotal p).homology n) ≅ ((mapBicomplex F K).partialTotal p).homology n :=
  (((K.partialTotal p).sc n).mapHomologyIso F).symm ≪≫
    (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n).mapIso
      (mapPartialTotalIso F K p)

/-- Coefficients on original total homology through the existing native total comparison. -/
def mapTotalHomologyIso (n : ℕ) :
    F.obj ((K.total (ComplexShape.down ℕ)).homology n) ≅
      ((mapBicomplex F K).total (ComplexShape.down ℕ)).homology n :=
  (((K.total (ComplexShape.down ℕ)).sc n).mapHomologyIso F).symm ≪≫
    (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n).mapIso
      (mapTotalIsoOfHasTotal F (ComplexShape.down ℕ) K)

/-- The original finite-to-total homology square commutes with coefficient coordinates. -/
@[reassoc]
theorem mapPartialTotalHomologyIso_hom_toTotal (n p : ℕ) :
    F.map (HomologicalComplex.homologyMap (K.partialTotalι p) n) ≫
        (mapTotalHomologyIso F K n).hom =
      (mapPartialTotalHomologyIso F K n p).hom ≫
        HomologicalComplex.homologyMap ((mapBicomplex F K).partialTotalι p) n := by
  have h₁ := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) n).map
      (K.partialTotalι p)) F
  change F.map (HomologicalComplex.homologyMap (K.partialTotalι p) n) ≫
      (((K.total (ComplexShape.down ℕ)).sc n).mapHomologyIso F).inv =
    (((K.partialTotal p).sc n).mapHomologyIso F).inv ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (K.partialTotalι p)) n at h₁
  have h₂ := congrArg (fun f ↦ HomologicalComplex.homologyMap f n)
    (mapPartialTotalIso_hom_toTotal F K p)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h₂
  dsimp only [mapPartialTotalHomologyIso, mapTotalHomologyIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]

end Homology

section Images

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Exact coefficients transport the actual finite homology image by the native
image-preservation isomorphism and the earned homology square. -/
def mapPartialTotalFiniteHomologyImageIso (n p : ℕ) :
    F.obj (image (HomologicalComplex.homologyMap (K.partialTotalι p) n)) ≅
      image (HomologicalComplex.homologyMap ((mapBicomplex F K).partialTotalι p) n) :=
  (PreservesImage.iso F (HomologicalComplex.homologyMap (K.partialTotalι p) n)).symm ≪≫
    (im (C := D)).mapIso (Arrow.isoMk'
      (F.map (HomologicalComplex.homologyMap (K.partialTotalι p) n))
      (HomologicalComplex.homologyMap ((mapBicomplex F K).partialTotalι p) n)
      (mapPartialTotalHomologyIso F K n p) (mapTotalHomologyIso F K n)
      (mapPartialTotalHomologyIso_hom_toTotal F K n p).symm)

/-- The finite image coefficient coordinate retains the original image inclusion. -/
@[reassoc]
theorem mapPartialTotalFiniteHomologyImageIso_hom_ι (n p : ℕ) :
    (mapPartialTotalFiniteHomologyImageIso F K n p).hom ≫
        image.ι (HomologicalComplex.homologyMap ((mapBicomplex F K).partialTotalι p) n) =
      F.map (image.ι (HomologicalComplex.homologyMap (K.partialTotalι p) n)) ≫
        (mapTotalHomologyIso F K n).hom := by
  dsimp only [mapPartialTotalFiniteHomologyImageIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  rw [Category.assoc, image.map_ι, ← Category.assoc, PreservesImage.inv_comp_image_ι_map]

/-- The original finite homology-filtration object has the transported image coordinate. -/
def mapPartialTotalFiniteHomologyFiltrationObjIso (n p : ℕ) :
    F.obj ((K.partialTotalHomologyFiltration n).obj ((p : ℤ) : EInt)) ≅
      ((mapBicomplex F K).partialTotalHomologyFiltration n).obj ((p : ℤ) : EInt) :=
  F.mapIso (K.partialTotalHomologyFiltrationObjIsoImage n p) ≪≫
    mapPartialTotalFiniteHomologyImageIso F K n p ≪≫
      ((mapBicomplex F K).partialTotalHomologyFiltrationObjIsoImage n p).symm

/-- Coefficient transport of a finite filtration object preserves its original inclusion. -/
@[reassoc]
theorem mapPartialTotalFiniteHomologyFiltrationObjIso_hom_ι (n p : ℕ) :
    (mapPartialTotalFiniteHomologyFiltrationObjIso F K n p).hom ≫
        ((mapBicomplex F K).partialTotalHomologyFiltration n).ι.app ((p : ℤ) : EInt) =
      F.map ((K.partialTotalHomologyFiltration n).ι.app ((p : ℤ) : EInt)) ≫
        (mapTotalHomologyIso F K n).hom := by
  dsimp only [mapPartialTotalFiniteHomologyFiltrationObjIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom]
  rw [← (mapBicomplex F K).partialTotalHomologyFiltrationObjIsoImage_hom_comp_ι n p]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [mapPartialTotalFiniteHomologyImageIso_hom_ι,
    ← Category.assoc, ← F.map_comp,
    K.partialTotalHomologyFiltrationObjIsoImage_hom_comp_ι]

end Images

end HomologicalComplex₂
