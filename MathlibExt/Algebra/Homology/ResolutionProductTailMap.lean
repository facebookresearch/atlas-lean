/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailSpectralObject
public import MathlibExt.Algebra.Homology.SpectralObject.MonicComplexDiagramMap
public import MathlibExt.CategoryTheory.Functor.IntegerCoconeEIntExtensionMap

/-!
# Actual product-tail maps and their quotient spectral objects

The native second-coordinate truncation functor maps a bicomplex morphism
and preserves its original projection. Native totalization followed by unop
therefore gives maps of the original chosen product totals and every tail.
Their direction is contravariant in a bicomplex over the opposite category.

The maps extend to both actual infinite endpoints and induce a morphism of
the original quotient spectral objects. Every interval component comes from
the native cokernel map, and its connecting square comes from the original
short exact quotient sequence. No bound or convergence assertion is added.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L M : HomologicalComplex₂ C (.down ℤ) (.down ℤ)}

/-- The original second-coordinate native truncation functor on a morphism. -/
def resolutionTailHom (φ : K ⟶ L) (a : ℤ) : K.resolutionTail a ⟶ L.resolutionTail a :=
  ((((ComplexShape.embeddingUpIntGE a).op.restrictionFunctor C) ⋙
    ((ComplexShape.embeddingUpIntGE a).op.extendFunctor C)).mapHomologicalComplex
      (.down ℤ)).map φ

@[simp]
theorem resolutionTailHom_f (φ : K ⟶ L) (a q : ℤ) :
    (resolutionTailHom φ a).f q =
      HomologicalComplex.stupidTruncMap (φ.f q) (ComplexShape.embeddingUpIntGE a).op := rfl

/-- The actual original projection is natural for every bicomplex map. -/
@[reassoc]
theorem resolutionTailProjection_hom (φ : K ⟶ L) (a : ℤ) :
    K.resolutionTailProjection a ≫ resolutionTailHom φ a =
      φ ≫ L.resolutionTailProjection a := by
  apply HomologicalComplex.Hom.ext
  funext q
  change (K.X q).πStupidTrunc (ComplexShape.embeddingUpIntGE a).op ≫
      HomologicalComplex.stupidTruncMap (φ.f q) (ComplexShape.embeddingUpIntGE a).op =
    φ.f q ≫ (L.X q).πStupidTrunc (ComplexShape.embeddingUpIntGE a).op
  exact HomologicalComplex.πStupidTrunc_naturality (φ.f q)
    (ComplexShape.embeddingUpIntGE a).op

@[simp]
theorem resolutionTailHom_id (K : HomologicalComplex₂ C (.down ℤ) (.down ℤ)) (a : ℤ) :
    resolutionTailHom (𝟙 K) a = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext q
  exact HomologicalComplex.stupidTruncMap_id (K.X q) (ComplexShape.embeddingUpIntGE a).op

@[reassoc (attr := simp)]
theorem resolutionTailHom_comp (φ : K ⟶ L) (ψ : L ⟶ M) (a : ℤ) :
    resolutionTailHom (φ ≫ ψ) a = resolutionTailHom φ a ≫ resolutionTailHom ψ a := by
  apply HomologicalComplex.Hom.ext
  funext q
  exact HomologicalComplex.stupidTruncMap_comp (φ.f q) (ψ.f q)
    (ComplexShape.embeddingUpIntGE a).op

variable {D : Type u} [Category.{v} D] [Abelian D]
  {K L : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)}
  [K.HasTotal (.down ℤ)] [L.HasTotal (.down ℤ)]

/-- The actual map on the same chosen opposite-category total. -/
def dualResolutionTotalHom (φ : K ⟶ L) : L.dualResolutionTotal ⟶ K.dualResolutionTotal :=
  (HomologicalComplex.unopFunctor D (.down ℤ)).map (total.map φ (.down ℤ)).op

/-- The actual product-tail map retains the original cutoff. -/
def dualResolutionTailHom (φ : K ⟶ L) (a : ℤ) :
    L.dualResolutionTail a ⟶ K.dualResolutionTail a := by
  letI := K.hasTotal_resolutionTail a
  letI := L.hasTotal_resolutionTail a
  exact (HomologicalComplex.unopFunctor D (.down ℤ)).map
    (total.map (resolutionTailHom φ a) (.down ℤ)).op

@[simp]
theorem dualResolutionTotalHom_id : dualResolutionTotalHom (𝟙 K) = 𝟙 _ := by
  simp only [dualResolutionTotalHom, total.map_id, op_id, Functor.map_id]

@[simp]
theorem dualResolutionTailHom_id (a : ℤ) : dualResolutionTailHom (𝟙 K) a = 𝟙 _ := by
  letI := K.hasTotal_resolutionTail a
  simp only [dualResolutionTailHom, resolutionTailHom_id, total.map_id, op_id, Functor.map_id]

/-- The actual tail map and chosen-total map retain the original inclusion square. -/
@[reassoc]
theorem dualResolutionTailHom_inclusion (φ : K ⟶ L) (a : ℤ) :
    dualResolutionTailHom φ a ≫ K.dualResolutionTailInclusion a =
      L.dualResolutionTailInclusion a ≫ dualResolutionTotalHom φ := by
  letI := K.hasTotal_resolutionTail a
  letI := L.hasTotal_resolutionTail a
  have h : total.map (K.resolutionTailProjection a) (.down ℤ) ≫
      total.map (resolutionTailHom φ a) (.down ℤ) =
    total.map φ (.down ℤ) ≫ total.map (L.resolutionTailProjection a) (.down ℤ) := by
    rw [← total.map_comp, resolutionTailProjection_hom, total.map_comp]
  simpa only [dualResolutionTailHom, dualResolutionTotalHom,
    dualResolutionTailInclusion, op_comp, Functor.map_comp] using
      congrArg (fun f => (HomologicalComplex.unopFunctor D (.down ℤ)).map f.op) h

/-- All nested-cutoff squares commute by the actual monic total inclusions. -/
@[reassoc]
theorem dualResolutionTailHom_cut (φ : K ⟶ L) (a b : ℤ) (hab : a ≤ b) :
    L.dualResolutionTailMap a b hab ≫ dualResolutionTailHom φ a =
      dualResolutionTailHom φ b ≫ K.dualResolutionTailMap a b hab := by
  apply (cancel_mono (K.dualResolutionTailInclusion a)).1
  simp only [Category.assoc, dualResolutionTailHom_inclusion,
    dualResolutionTailHom_inclusion_assoc, dualResolutionTailMap_inclusion,
    dualResolutionTailMap_inclusion_assoc]

/-- The native map on the original finite quotient of two tails. -/
def dualResolutionTailIntervalHom (φ : K ⟶ L) (a b : ℤ) (hab : a ≤ b) :
    cokernel (L.dualResolutionTailMap a b hab) ⟶
      cokernel (K.dualResolutionTailMap a b hab) :=
  cokernel.map _ _ (dualResolutionTailHom φ b) (dualResolutionTailHom φ a)
    (dualResolutionTailHom_cut φ a b hab)

@[reassoc (attr := simp)]
theorem dualResolutionTailIntervalHom_π (φ : K ⟶ L) (a b : ℤ) (hab : a ≤ b) :
    cokernel.π (L.dualResolutionTailMap a b hab) ≫ dualResolutionTailIntervalHom φ a b hab =
      dualResolutionTailHom φ a ≫ cokernel.π (K.dualResolutionTailMap a b hab) := by
  simp only [dualResolutionTailIntervalHom, cokernel.map, cokernel.π_desc]

/-- Every finite integer index retains its actual original-tail map. -/
def dualResolutionTailFunctorHom (φ : K ⟶ L) :
    L.dualResolutionTailFunctor ⟶ K.dualResolutionTailFunctor where
  app i := dualResolutionTailHom φ (-i)
  naturality i j f :=
    dualResolutionTailHom_cut φ (-j) (-i) (by have h := leOfHom f; omega)

/-- Extend the actual product-tail map, including the chosen total at top. -/
def dualResolutionTailEIntHom (φ : K ⟶ L) :
    L.dualResolutionTailEIntFunctor ⟶ K.dualResolutionTailEIntFunctor :=
  Functor.integerCoconeEIntExtensionMap
    (fun i => L.dualResolutionTailInclusion (-i))
    (by intro i j f; exact L.dualResolutionTailMap_inclusion (-j) (-i)
      (by have h := leOfHom f; omega))
    (fun i => K.dualResolutionTailInclusion (-i))
    (by intro i j f; exact K.dualResolutionTailMap_inclusion (-j) (-i)
      (by have h := leOfHom f; omega))
    (dualResolutionTailFunctorHom φ) (dualResolutionTotalHom φ)
    (fun i => (dualResolutionTailHom_inclusion φ (-i)).symm)

@[simp]
theorem dualResolutionTailEIntHom_app_bot (φ : K ⟶ L) :
    (dualResolutionTailEIntHom φ).app ⊥ = 𝟙 (0 : CochainComplex D ℤ) := rfl

@[simp]
theorem dualResolutionTailEIntHom_app_coe (φ : K ⟶ L) (i : ℤ) :
    (dualResolutionTailEIntHom φ).app (i : EInt) = dualResolutionTailHom φ (-i) := rfl

@[simp]
theorem dualResolutionTailEIntHom_app_top (φ : K ⟶ L) :
    (dualResolutionTailEIntHom φ).app ⊤ = dualResolutionTotalHom φ := rfl

/-- The morphism of the actual native quotient spectral objects. -/
def dualResolutionTailSpectralObjectMap (φ : K ⟶ L) :
    L.dualResolutionTailSpectralObject ⟶ K.dualResolutionTailSpectralObject :=
  CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagramMap
    (dualResolutionTailEIntHom φ)
    (fun f => L.dualResolutionTailEIntFunctor_map_mono f)
    (fun f => K.dualResolutionTailEIntFunctor_map_mono f)

/-- Every interval component is homology of the original native cokernel map. -/
@[simp]
theorem dualResolutionTailSpectralObjectMap_hom_app (φ : K ⟶ L)
    (n : ℤ) (S : CategoryTheory.ComposableArrows EInt 1) :
    ((dualResolutionTailSpectralObjectMap φ).hom n).app S =
      HomologicalComplex.homologyMap
        ((CategoryTheory.Abelian.SpectralObject.intervalQuotientDiagramMap
          (dualResolutionTailEIntHom φ)).app S) n := rfl

/-- The actual full-interval spectral-object component is the same
chosen-total cohomology map, through the native zero-cokernel charts. -/
@[reassoc]
theorem dualResolutionTailSpectralObjectMap_full (φ : K ⟶ L) (n : ℤ) :
    ((dualResolutionTailSpectralObjectMap φ).hom n).app
        (CategoryTheory.ComposableArrows.mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≫
          (K.dualResolutionTailSpectralObjectFullIso n).hom =
      (L.dualResolutionTailSpectralObjectFullIso n).hom ≫
        HomologicalComplex.homologyMap (dualResolutionTotalHom φ) n := by
  let a :=
    (CategoryTheory.Abelian.SpectralObject.intervalQuotientDiagramMap
      (dualResolutionTailEIntHom φ)).app
      (CategoryTheory.ComposableArrows.mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le)))
  have ha : a ≫ (cokernelZeroIsoTarget
        (X := (0 : CochainComplex D ℤ)) (Y := K.dualResolutionTotal)).hom =
      (cokernelZeroIsoTarget
        (X := (0 : CochainComplex D ℤ)) (Y := L.dualResolutionTotal)).hom ≫
          dualResolutionTotalHom φ := by
    apply (cancel_epi (cokernel.π
      (0 : (0 : CochainComplex D ℤ) ⟶ L.dualResolutionTotal))).1
    change cokernel.π (0 : (0 : CochainComplex D ℤ) ⟶ L.dualResolutionTotal) ≫
        cokernel.map (0 : (0 : CochainComplex D ℤ) ⟶ L.dualResolutionTotal)
          (0 : (0 : CochainComplex D ℤ) ⟶ K.dualResolutionTotal)
          (𝟙 (0 : CochainComplex D ℤ)) (dualResolutionTotalHom φ) (by simp) ≫
            (cokernelZeroIsoTarget
              (X := (0 : CochainComplex D ℤ)) (Y := K.dualResolutionTotal)).hom =
      cokernel.π (0 : (0 : CochainComplex D ℤ) ⟶ L.dualResolutionTotal) ≫
        (cokernelZeroIsoTarget
          (X := (0 : CochainComplex D ℤ)) (Y := L.dualResolutionTotal)).hom ≫
            dualResolutionTotalHom φ
    simp only [Category.assoc, cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc,
      cokernelZeroIsoTarget_hom, Category.id_comp, Category.comp_id]
  change HomologicalComplex.homologyMap a n ≫
      HomologicalComplex.homologyMap
        (cokernelZeroIsoTarget (X := (0 : CochainComplex D ℤ))
          (Y := K.dualResolutionTotal)).hom n =
    HomologicalComplex.homologyMap
      (cokernelZeroIsoTarget (X := (0 : CochainComplex D ℤ))
        (Y := L.dualResolutionTotal)).hom n ≫
          HomologicalComplex.homologyMap (dualResolutionTotalHom φ) n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, ha]

variable {M : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)} [M.HasTotal (.down ℤ)]

@[reassoc (attr := simp)]
theorem dualResolutionTotalHom_comp (φ : K ⟶ L) (ψ : L ⟶ M) :
    dualResolutionTotalHom (φ ≫ ψ) =
      dualResolutionTotalHom ψ ≫ dualResolutionTotalHom φ := by
  simp only [dualResolutionTotalHom, total.map_comp, op_comp, Functor.map_comp]

@[reassoc (attr := simp)]
theorem dualResolutionTailHom_comp (φ : K ⟶ L) (ψ : L ⟶ M) (a : ℤ) :
    dualResolutionTailHom (φ ≫ ψ) a =
      dualResolutionTailHom ψ a ≫ dualResolutionTailHom φ a := by
  letI := K.hasTotal_resolutionTail a
  letI := L.hasTotal_resolutionTail a
  letI := M.hasTotal_resolutionTail a
  simp only [dualResolutionTailHom, resolutionTailHom_comp, total.map_comp,
    op_comp, Functor.map_comp]

@[simp]
theorem dualResolutionTailEIntHom_id : dualResolutionTailEIntHom (𝟙 K) = 𝟙 _ := by
  ext i
  induction i using WithBotTop.rec
  all_goals simp only [dualResolutionTailEIntHom_app_bot,
    dualResolutionTailEIntHom_app_coe, dualResolutionTailEIntHom_app_top,
    dualResolutionTailHom_id, dualResolutionTotalHom_id, NatTrans.id_app]

@[reassoc (attr := simp)]
theorem dualResolutionTailEIntHom_comp (φ : K ⟶ L) (ψ : L ⟶ M) :
    dualResolutionTailEIntHom (φ ≫ ψ) =
      dualResolutionTailEIntHom ψ ≫ dualResolutionTailEIntHom φ := by
  ext i
  induction i using WithBotTop.rec
  all_goals simp only [NatTrans.comp_app, dualResolutionTailEIntHom_app_bot,
    dualResolutionTailEIntHom_app_coe, dualResolutionTailEIntHom_app_top,
    dualResolutionTailHom_comp, dualResolutionTotalHom_comp, Category.id_comp]

@[simp]
theorem dualResolutionTailSpectralObjectMap_id :
    dualResolutionTailSpectralObjectMap (𝟙 K) = 𝟙 _ := by
  unfold dualResolutionTailSpectralObjectMap
  rw [dualResolutionTailEIntHom_id,
    CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagramMap_id]

@[reassoc (attr := simp)]
theorem dualResolutionTailSpectralObjectMap_comp (φ : K ⟶ L) (ψ : L ⟶ M) :
    dualResolutionTailSpectralObjectMap (φ ≫ ψ) =
      dualResolutionTailSpectralObjectMap ψ ≫ dualResolutionTailSpectralObjectMap φ := by
  unfold dualResolutionTailSpectralObjectMap
  rw [dualResolutionTailEIntHom_comp,
    CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagramMap_comp]

end HomologicalComplex₂
