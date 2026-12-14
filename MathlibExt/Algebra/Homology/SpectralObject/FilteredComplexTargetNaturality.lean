/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexTarget
public import MathlibExt.Algebra.Homology.HomologicalComplexTargetUnopNaturality

/-!
# Target transformations and interval spectral objects

Arbitrary natural transformations between exact additive target functors map
spectral objects through their original interval components. The computed
cochain-interval, homology and whole spectral-object comparisons are natural in
these transformations. No invertibility condition is imposed on the transformation.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows HomologicalComplex

universe uD vD uE vE uI vI

namespace CategoryTheory.Abelian.SpectralObject

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {I : Type uI} [Category.{vI} I]
  {H J : D ⥤ E} [H.Additive] [J.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [PreservesFiniteLimits J] [PreservesFiniteColimits J]

/-- A target transformation maps every original interval object and connecting map. -/
def mapFunctorTargetHom (X : SpectralObject D I) (τ : H ⟶ J) :
    X.mapFunctor H ⟶ X.mapFunctor J where
  hom n := Functor.whiskerLeft (X.H n) τ
  comm n n' hn i j k f g := τ.naturality (X.δ f g n n' hn)

@[simp]
theorem mapFunctorTargetHom_hom_app (X : SpectralObject D I) (τ : H ⟶ J)
    (n : ℤ) (S : ComposableArrows I 1) :
    ((mapFunctorTargetHom X τ).hom n).app S = τ.app ((X.H n).obj S) := rfl

/-- Target transformations commute with the computed original interval cokernel comparison. -/
@[reassoc]
theorem intervalQuotientTargetIso_naturality_target
    (F : I ⥤ CochainComplex D ℤ) (τ : H ⟶ J) (S : ComposableArrows I 1) :
    (τ.mapHomologicalComplex (.up ℤ)).app ((intervalQuotientFunctor F).obj S) ≫
        (intervalQuotientTargetIso F J).hom.app S =
      (intervalQuotientTargetIso F H).hom.app S ≫
        (intervalQuotientNatTrans (Functor.whiskerLeft F
          (τ.mapHomologicalComplex (.up ℤ)))).app S := by
  apply (cancel_epi ((H.mapHomologicalComplex (.up ℤ)).map
    (cokernel.π (F.map S.hom)))).1
  simp only [Category.assoc]
  rw [← Category.assoc, (τ.mapHomologicalComplex (.up ℤ)).naturality,
    Category.assoc, intervalQuotientTargetIso_π F J S,
    intervalQuotientTargetIso_π_assoc F H S, intervalQuotientNatTrans_π]

/-- The canonical interval homology comparison retains the actual target coefficient map. -/
@[reassoc]
theorem intervalHomologyTargetIso_naturality_target
    (F : I ⥤ CochainComplex D ℤ) (τ : H ⟶ J) (n : ℤ) (S : ComposableArrows I 1) :
    τ.app (((intervalQuotientFunctor F).obj S).homology n) ≫
        ((intervalHomologyTargetIso F J n).app S).hom =
      ((intervalHomologyTargetIso F H n).app S).hom ≫
        homologyMap ((intervalQuotientNatTrans (Functor.whiskerLeft F
          (τ.mapHomologicalComplex (.up ℤ)))).app S) n := by
  let Q := (intervalQuotientFunctor F).obj S
  have hc : τ.app (Q.homology n) ≫ ((Q.sc n).mapHomologyIso J).inv =
      ((Q.sc n).mapHomologyIso H).inv ≫
        homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app Q) n := by
    simpa only [HomologicalComplex.homologyMap] using
      NatTrans.app_homology_comp_mapHomologyIso_inv τ (Q.sc n)
  have hq := congrArg (fun f => homologyMap f n)
    (intervalQuotientTargetIso_naturality_target F τ S)
  simp only [homologyMap_comp] at hq
  simp only [intervalHomologyTargetIso_hom_app, Category.assoc]
  calc
    _ = (τ.app (Q.homology n) ≫ ((Q.sc n).mapHomologyIso J).inv) ≫
        homologyMap ((intervalQuotientTargetIso F J).hom.app S) n := by
      simp only [Q, Category.assoc]
    _ = (((Q.sc n).mapHomologyIso H).inv ≫
        homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app Q) n) ≫
          homologyMap ((intervalQuotientTargetIso F J).hom.app S) n := by rw [hc]
    _ = _ := by
      simpa only [Q, Category.assoc] using
        congrArg (fun f => ((Q.sc n).mapHomologyIso H).inv ≫ f) hq

/-- All original interval components give the whole spectral-object target naturality square. -/
theorem ofMonicComplexDiagramTargetIso_naturality_target
    (F : I ⥤ CochainComplex D ℤ)
    (hF : ∀ {i j : I} (f : i ⟶ j), Mono (F.map f)) (τ : H ⟶ J) :
    mapFunctorTargetHom (ofMonicComplexDiagram F hF) τ ≫
        (ofMonicComplexDiagramTargetIso F J hF).hom =
      (ofMonicComplexDiagramTargetIso F H hF).hom ≫
        ofMonicComplexDiagramMap
          (fun f => by letI := hF f; infer_instance)
          (fun f => by letI := hF f; infer_instance)
          (Functor.whiskerLeft F (τ.mapHomologicalComplex (.up ℤ))) := by
  apply SpectralObject.Hom.ext
  funext n
  ext S
  simpa only [SpectralObject.comp_hom, NatTrans.comp_app,
    mapFunctorTargetHom_hom_app, ofMonicComplexDiagramTargetIso_hom_app,
    ofMonicComplexDiagramMap_hom_app] using
    intervalHomologyTargetIso_naturality_target F τ n S

/-- The target transformation preserves the original spectral-object boundary explicitly. -/
@[reassoc]
theorem mapFunctorTargetHom_δ (X : SpectralObject D I) (τ : H ⟶ J)
    {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (n n' : ℤ) (hn : n + 1 = n') :
    H.map (X.δ f g n n' hn) ≫ τ.app ((X.H n').obj (mk₁ f)) =
      τ.app ((X.H n).obj (mk₁ g)) ≫ J.map (X.δ f g n n' hn) :=
  (mapFunctorTargetHom X τ).comm n n' hn f g

end CategoryTheory.Abelian.SpectralObject
