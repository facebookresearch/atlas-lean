/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Embedding.CoefficientTransport
public import MathlibExt.Algebra.Homology.PartialTotalFiniteColumnComparison
public import MathlibExt.Algebra.Homology.TotalComplexMap
public import MathlibExt.Algebra.Homology.TotalCoefficientNaturality
public import MathlibExt.Algebra.Homology.PartialTotalFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Original partial-total comparisons under coefficient functors

The existing finite-fiber total comparison and native first-coordinate stupid
truncation give a coefficient comparison for every original partial total.
It is natural in the bicomplex and identifies the actual mapped partial-total
morphism with coefficient transport of the original morphism.

The original zero and successor sequences are split in every degree. Consequently
their coefficient images are short exact for any additive functor. Preservation
of homology is used separately to transport the finite-row quasi-isomorphism
criterion. No preservation of injectives or infinite products is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v u' v'

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]
  {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- Coefficients commute with the actual finite partial total, through the existing
finite-fiber total comparison and the original stupid-truncation coordinate. -/
def mapPartialTotalIso (K : HomologicalComplex₂ C (ComplexShape.down ℕ)
    (ComplexShape.down ℕ)) (N : ℕ) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (K.partialTotal N) ≅
      (mapBicomplex F K).partialTotal N :=
  mapTotalIsoOfHasTotal F (ComplexShape.down ℕ) (K.firstStupidTrunc N) ≪≫
    total.mapIso
      (HomologicalComplex.mapStupidTruncIso (F.mapHomologicalComplex (ComplexShape.down ℕ))
        (ComplexShape.embeddingDownNatInitialSegment N) K) (ComplexShape.down ℕ)

/-- The coefficient comparison intertwines the original partial-total map with
the actual partial-total map of the mapped bicomplex morphism. -/
@[reassoc]
theorem mapPartialTotalIso_hom_naturality (φ : K ⟶ L) (N : ℕ) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (K.partialTotalHom φ N) ≫
        (mapPartialTotalIso F L N).hom =
      (mapPartialTotalIso F K N).hom ≫
        (mapBicomplex F K).partialTotalHom ((mapBicomplexFunctor F).map φ) N := by
  let G := F.mapHomologicalComplex (ComplexShape.down ℕ)
  let e := ComplexShape.embeddingDownNatInitialSegment N
  change G.map (total.map (HomologicalComplex.stupidTruncMap φ e) (ComplexShape.down ℕ)) ≫
      ((mapTotalIsoOfHasTotal F (ComplexShape.down ℕ) (L.firstStupidTrunc N)).hom ≫
        total.map (HomologicalComplex.mapStupidTruncIso G e L).hom (ComplexShape.down ℕ)) =
    ((mapTotalIsoOfHasTotal F (ComplexShape.down ℕ) (K.firstStupidTrunc N)).hom ≫
        total.map (HomologicalComplex.mapStupidTruncIso G e K).hom (ComplexShape.down ℕ)) ≫
      total.map (HomologicalComplex.stupidTruncMap ((mapBicomplexFunctor F).map φ) e)
        (ComplexShape.down ℕ)
  rw [← Category.assoc,
    mapTotalIsoOfHasTotal_hom_naturality F (ComplexShape.down ℕ)
      (K.firstStupidTrunc N) (L.firstStupidTrunc N) (HomologicalComplex.stupidTruncMap φ e),
    Category.assoc, ← total.map_comp,
    HomologicalComplex.mapStupidTruncIso_hom_naturality G e φ,
    total.map_comp, ← Category.assoc]

/-- Natural coefficient comparison over all bicomplexes at the original fixed cutoff. -/
def mapPartialTotalNatIso (N : ℕ) :
    partialTotalStageFunctor (C := C) N ⋙ F.mapHomologicalComplex (ComplexShape.down ℕ) ≅
      mapBicomplexFunctor F ⋙ partialTotalStageFunctor (C := D) N :=
  NatIso.ofComponents (fun K ↦ mapPartialTotalIso F K N)
    (fun {K L} (φ : K ⟶ L) ↦ mapPartialTotalIso_hom_naturality F φ N)

/-- Arbitrary coefficient transformations commute with the original finite
partial-total comparisons and the actual mapped bicomplex morphism. -/
@[reassoc]
theorem mapPartialTotalIso_hom_coefficient_naturality
    {G : C ⥤ D} [G.Additive] (α : F ⟶ G)
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (N : ℕ) :
    (α.mapHomologicalComplex (ComplexShape.down ℕ)).app (K.partialTotal N) ≫
        (mapPartialTotalIso G K N).hom =
      (mapPartialTotalIso F K N).hom ≫
        (mapBicomplex F K).partialTotalHom
          (((α.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
            (ComplexShape.down ℕ)).app K) N := by
  let e := ComplexShape.embeddingDownNatInitialSegment N
  change (α.mapHomologicalComplex (ComplexShape.down ℕ)).app
      ((K.firstStupidTrunc N).total (ComplexShape.down ℕ)) ≫
      ((mapTotalIsoOfHasTotal G (ComplexShape.down ℕ) (K.firstStupidTrunc N)).hom ≫
        total.map (HomologicalComplex.mapStupidTruncIso
          (G.mapHomologicalComplex (ComplexShape.down ℕ)) e K).hom (ComplexShape.down ℕ)) =
    ((mapTotalIsoOfHasTotal F (ComplexShape.down ℕ) (K.firstStupidTrunc N)).hom ≫
        total.map (HomologicalComplex.mapStupidTruncIso
          (F.mapHomologicalComplex (ComplexShape.down ℕ)) e K).hom (ComplexShape.down ℕ)) ≫
      total.map (HomologicalComplex.stupidTruncMap
        (((α.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
          (ComplexShape.down ℕ)).app K) e) (ComplexShape.down ℕ)
  rw [← Category.assoc,
    mapTotalIsoOfHasTotal_coefficient_naturality F G (ComplexShape.down ℕ)
      (K.firstStupidTrunc N) α, Category.assoc, ← total.map_comp,
    HomologicalComplex.mapStupidTruncIso_hom_coefficient_naturality
      (F.mapHomologicalComplex (ComplexShape.down ℕ)) e
      (α.mapHomologicalComplex (ComplexShape.down ℕ)) K,
    total.map_comp, ← Category.assoc]

/-- The two actual finite partial-total morphisms have the same quasi-isomorphism
property under the coefficient comparison. Exactness of the functor is not used here. -/
theorem quasiIso_mapPartialTotalHom_iff (φ : K ⟶ L) (N : ℕ) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (K.partialTotalHom φ N)) ↔
      QuasiIso ((mapBicomplex F K).partialTotalHom ((mapBicomplexFunctor F).map φ) N) :=
  HomologicalComplex.quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoOfNatIso (mapPartialTotalNatIso F N) (Arrow.mk φ))

/-- An additive functor preserves the original stage short exact sequences because
their degreewise splittings are mapped by the native splitting functor. -/
theorem mapPartialTotalStepShortExact
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (p : ℕ) :
    ((K.partialTotalStepShortComplex p).map
      (F.mapHomologicalComplex (ComplexShape.down ℕ))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  cases p with
  | zero => exact ((K.partialTotalZeroDegreeSplitting n).map F).shortExact
  | succ p => exact ((K.partialTotalSuccDegreeSplitting p n).map F).shortExact

section Homology

variable [F.PreservesHomology]

/-- Homology-preserving coefficients carry the original finite-row criterion to
the actual partial total of the mapped bicomplex. -/
theorem quasiIso_partialTotalHom_mapBicomplex_of_rows (φ : K ⟶ L) (N : ℕ)
    (hφ : ∀ p : ℕ, p ≤ N → QuasiIso (φ.f p)) :
    QuasiIso ((mapBicomplex F K).partialTotalHom ((mapBicomplexFunctor F).map φ) N) := by
  letI : QuasiIso (K.partialTotalHom φ N) := quasiIso_partialTotalHom_of_rows φ N hφ
  exact (quasiIso_mapPartialTotalHom_iff F φ N).1 inferInstance

end Homology

end HomologicalComplex₂
