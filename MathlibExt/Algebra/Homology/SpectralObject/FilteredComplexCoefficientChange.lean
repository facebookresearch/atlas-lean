/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.Algebra.Homology.SpectralObject.CoefficientChange
public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexNaturality
public import MathlibExt.Algebra.Homology.ExactFunctorConnecting
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Coefficient change for spectral objects of monomorphic complex diagrams

An additive functor U : C → D preserving homology preserves the quotient sequences of
a monomorphic cochain diagram F. The preserved-cokernel isomorphisms identify the mapped
interval complexes with the intervals of the mapped diagram. Combining these with the
homology comparison gives a spectral-object isomorphism. Its connecting square follows
from the actual quotient-sequence map and the coefficient comparison for a short exact
sequence; neither the comparison nor its boundary square is an input.

The construction uses arbitrary indexing categories and independent coefficient-category
object and morphism universes. No monoidal, projective or injective structure is required.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC uD vD uI vI

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} [Category.{vI} ι]

section Quotients

variable (U : C ⥤ D) [U.PreservesZeroMorphisms] [U.PreservesHomology]

attribute [local instance] Functor.PreservesHomology.preservesCokernel

/-- A zero-, kernel- and cokernel-preserving functor U carries the interval quotient
functor of a diagram F to the quotient functor of F followed by U. The component is the
preserved-cokernel isomorphism at the actual interval arrow. -/
def intervalQuotientFunctorMapIso (F : ι ⥤ C) :
    intervalQuotientFunctor F ⋙ U ≅ intervalQuotientFunctor (F ⋙ U) :=
  NatIso.ofComponents (fun S => PreservesCokernel.iso U (F.map S.hom)) (by
    intro S T φ
    have h : F.map S.hom ≫ F.map (ComposableArrows.app' φ 1) =
        F.map (ComposableArrows.app' φ 0) ≫ F.map T.hom :=
      (F.map_comp _ _).symm.trans
        ((F.congr_map (ComposableArrows.naturality' φ 0 1)).trans (F.map_comp _ _))
    exact (preserves_cokernel_iso_comp_cokernel_map
      (G := U) (f := F.map S.hom) (g := F.map T.hom)
      (F.map (ComposableArrows.app' φ 0)) (F.map (ComposableArrows.app' φ 1)) h).symm)

/-- The coefficient-change isomorphism of an interval quotient sends U of the original
quotient projection to the quotient projection of the mapped interval arrow. -/
@[reassoc (attr := simp)]
theorem intervalQuotientFunctorMapIso_π_hom (F : ι ⥤ C) (S : ComposableArrows ι 1) :
    U.map (cokernel.π (F.map S.hom)) ≫ (intervalQuotientFunctorMapIso U F).hom.app S =
      cokernel.π ((F ⋙ U).map S.hom) :=
  PreservesCokernel.π_iso_hom U (F.map S.hom)

/-- The inverse interval comparison carries the mapped quotient projection back to U
of the original quotient projection. -/
@[reassoc (attr := simp)]
theorem intervalQuotientFunctorMapIso_π_inv (F : ι ⥤ C) (S : ComposableArrows ι 1) :
    cokernel.π ((F ⋙ U).map S.hom) ≫ (intervalQuotientFunctorMapIso U F).inv.app S =
      U.map (cokernel.π (F.map S.hom)) := by
  let e := (intervalQuotientFunctorMapIso U F).app S
  apply (cancel_mono e.hom).1
  calc
    (cokernel.π ((F ⋙ U).map S.hom) ≫ e.inv) ≫ e.hom =
        cokernel.π ((F ⋙ U).map S.hom) := by
          rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    _ = U.map (cokernel.π (F.map S.hom)) ≫ e.hom :=
      (intervalQuotientFunctorMapIso_π_hom U F S).symm

/-- The interval comparison is natural in a transformation η of the original diagrams.
Its square is induced by the same lower- and upper-endpoint maps of η. -/
@[reassoc]
theorem intervalQuotientFunctorMapIso_naturality {F G : ι ⥤ C} (η : F ⟶ G)
    (S : ComposableArrows ι 1) :
    U.map ((intervalQuotientNatTrans η).app S) ≫
        (intervalQuotientFunctorMapIso U G).hom.app S =
      (intervalQuotientFunctorMapIso U F).hom.app S ≫
        (intervalQuotientNatTrans (Functor.whiskerRight η U)).app S := by
  exact (preserves_cokernel_iso_comp_cokernel_map
    (G := U) (f := F.map S.hom) (g := G.map S.hom)
    (η.app (S.obj' 0)) (η.app (S.obj' 1)) (η.naturality S.hom)).symm

/-- A natural transformation γ of coefficient functors commutes with the interval
cokernel comparisons. On the original quotient it is γ at that quotient object; on
the mapped diagrams it is the quotient map of the actual endpoint components of γ. -/
@[reassoc]
theorem intervalQuotientFunctorMapIso_naturality_coefficient
    {V : C ⥤ D} [V.PreservesZeroMorphisms] [V.PreservesHomology]
    (γ : U ⟶ V) (F : ι ⥤ C) (S : ComposableArrows ι 1) :
    (intervalQuotientFunctorMapIso U F).hom.app S ≫
        (intervalQuotientNatTrans (Functor.whiskerLeft F γ)).app S =
      γ.app ((intervalQuotientFunctor F).obj S) ≫
        (intervalQuotientFunctorMapIso V F).hom.app S := by
  let eU := (intervalQuotientFunctorMapIso U F).app S
  let eV := (intervalQuotientFunctorMapIso V F).app S
  let qγ := (intervalQuotientNatTrans (Functor.whiskerLeft F γ)).app S
  let pU := U.map (cokernel.π (F.map S.hom))
  let pV := V.map (cokernel.π (F.map S.hom))
  have hpU : pU ≫ eU.hom = cokernel.π ((F ⋙ U).map S.hom) :=
    intervalQuotientFunctorMapIso_π_hom U F S
  have hpV : pV ≫ eV.hom = cokernel.π ((F ⋙ V).map S.hom) :=
    intervalQuotientFunctorMapIso_π_hom V F S
  have hq : cokernel.π ((F ⋙ U).map S.hom) ≫ qγ =
      γ.app (F.obj (S.obj' 1)) ≫ cokernel.π ((F ⋙ V).map S.hom) :=
    intervalQuotientNatTrans_π (Functor.whiskerLeft F γ) S
  have hγ : pU ≫ γ.app (cokernel (F.map S.hom)) =
      γ.app (F.obj (S.obj' 1)) ≫ pV := γ.naturality (cokernel.π (F.map S.hom))
  apply (cancel_epi pU).1
  change pU ≫ (eU.hom ≫ qγ) = pU ≫ (γ.app (cokernel (F.map S.hom)) ≫ eV.hom)
  calc
    _ = (pU ≫ eU.hom) ≫ qγ := (Category.assoc _ _ _).symm
    _ = cokernel.π ((F ⋙ U).map S.hom) ≫ qγ := congrArg (fun q => q ≫ qγ) hpU
    _ = γ.app (F.obj (S.obj' 1)) ≫ cokernel.π ((F ⋙ V).map S.hom) := hq
    _ = γ.app (F.obj (S.obj' 1)) ≫ (pV ≫ eV.hom) :=
      congrArg (fun q => γ.app (F.obj (S.obj' 1)) ≫ q) hpV.symm
    _ = (γ.app (F.obj (S.obj' 1)) ≫ pV) ≫ eV.hom := (Category.assoc _ _ _).symm
    _ = (pU ≫ γ.app (cokernel (F.map S.hom))) ≫ eV.hom :=
      congrArg (fun q => q ≫ eV.hom) hγ.symm
    _ = _ := Category.assoc _ _ _

/-- Applying U to a quotient sequence and comparing its three interval objects gives
an isomorphism with the quotient sequence of the mapped diagram. -/
def intervalQuotientSequenceMapFunctorIso (F : ι ⥤ C) (S : ComposableArrows ι 2) :
    (intervalQuotientSequence F S).map U ≅ intervalQuotientSequence (F ⋙ U) S :=
  ShortComplex.isoMk
    ((intervalQuotientFunctorMapIso U F).app ((functorArrows ι 0 1 2).obj S))
    ((intervalQuotientFunctorMapIso U F).app ((functorArrows ι 0 2 2).obj S))
    ((intervalQuotientFunctorMapIso U F).app ((functorArrows ι 1 2 2).obj S)) (by
      rw [← intervalQuotientSequence_f, ← intervalQuotientSequence_f]
      exact ((intervalQuotientFunctorMapIso U F).hom.naturality
        ((mapFunctorArrows ι 0 1 0 2 2).app S)).symm) (by
      rw [← intervalQuotientSequence_g, ← intervalQuotientSequence_g]
      exact ((intervalQuotientFunctorMapIso U F).hom.naturality
        ((mapFunctorArrows ι 0 2 1 2 2).app S)).symm)

end Quotients

section Cochain

variable (U : C ⥤ D) [U.Additive] [U.PreservesHomology]

private theorem mapComplex_preservesHomology :
    (U.mapHomologicalComplex (ComplexShape.up ℤ)).PreservesHomology := by
  let : PreservesFiniteLimits U := Functor.preservesFiniteLimits_of_preservesHomology U
  let : PreservesFiniteColimits U := Functor.preservesFiniteColimits_of_preservesHomology U
  infer_instance

attribute [local instance] mapComplex_preservesHomology

/-- An additive homology-preserving functor maps a monomorphic cochain diagram to a
monomorphic cochain diagram. The mapped chain maps are monomorphisms because the
coefficient functor preserves finite limits. -/
theorem mapMonicComplexDiagram_mono (F : ι ⥤ CochainComplex C ℤ)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    {i j : ι} (f : i ⟶ j) :
    Mono ((F ⋙ U.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  have := hF f
  change Mono ((U.mapHomologicalComplex (ComplexShape.up ℤ)).map (F.map f))
  infer_instance

/-- Mapping the interval complex of a cochain diagram by U is canonically isomorphic
to the interval complex formed after mapping the diagram. -/
def intervalComplexMapFunctorIso (F : ι ⥤ CochainComplex C ℤ)
    (S : ComposableArrows ι 1) :
    (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((intervalQuotientFunctor F).obj S) ≅
      (intervalQuotientFunctor
        (F ⋙ U.mapHomologicalComplex (ComplexShape.up ℤ))).obj S :=
  (intervalQuotientFunctorMapIso (U.mapHomologicalComplex (ComplexShape.up ℤ)) F).app S

/-- The degree-n interval cohomology comparison first compares homology after U with
U of homology, then compares the actual mapped quotient complex with the mapped
diagram's quotient. It is natural in every interval arrow. -/
def intervalHomologyMapFunctorIso (F : ι ⥤ CochainComplex C ℤ) (n : ℤ) :
    (intervalQuotientFunctor F ⋙
        HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) ⋙ U ≅
      intervalQuotientFunctor (F ⋙ U.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
        HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (HomologicalComplex.mapHomologyFunctorIso (c := ComplexShape.up ℤ) n U).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (intervalQuotientFunctorMapIso (U.mapHomologicalComplex (ComplexShape.up ℤ)) F)
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n)

/-- At an interval S, the homology comparison is the inverse preserved-homology map
followed by homology of the preserved-cokernel comparison. -/
theorem intervalHomologyMapFunctorIso_hom_app (F : ι ⥤ CochainComplex C ℤ)
    (n : ℤ) (S : ComposableArrows ι 1) :
    (intervalHomologyMapFunctorIso U F n).hom.app S =
      (HomologicalComplex.mapHomologyFunctorIso (c := ComplexShape.up ℤ) n U).inv.app
          ((intervalQuotientFunctor F).obj S) ≫
        HomologicalComplex.homologyMap (intervalComplexMapFunctorIso U F S).hom n := by
  dsimp [intervalHomologyMapFunctorIso]
  simp only [Category.id_comp, Category.comp_id]

/-- The inverse interval comparison is homology of the inverse quotient comparison,
followed by the preserved-homology map. -/
theorem intervalHomologyMapFunctorIso_inv_app (F : ι ⥤ CochainComplex C ℤ)
    (n : ℤ) (S : ComposableArrows ι 1) :
    (intervalHomologyMapFunctorIso U F n).inv.app S =
      HomologicalComplex.homologyMap (intervalComplexMapFunctorIso U F S).inv n ≫
        (HomologicalComplex.mapHomologyFunctorIso (c := ComplexShape.up ℤ) n U).hom.app
          ((intervalQuotientFunctor F).obj S) := by
  dsimp [intervalHomologyMapFunctorIso]
  simp only [Category.id_comp, Category.comp_id]

/-- The coefficient homology comparison is natural in an actual transformation of
cochain diagrams, even before imposing monicity. Its two sides use the quotient map
before coefficient change and the quotient map of the mapped transformation. -/
@[reassoc]
theorem intervalHomologyMapFunctorIso_naturality
    {F G : ι ⥤ CochainComplex C ℤ} (η : F ⟶ G) (n : ℤ) (S : ComposableArrows ι 1) :
    U.map (HomologicalComplex.homologyMap ((intervalQuotientNatTrans η).app S) n) ≫
        (intervalHomologyMapFunctorIso U G n).hom.app S =
      (intervalHomologyMapFunctorIso U F n).hom.app S ≫
        HomologicalComplex.homologyMap
          ((intervalQuotientNatTrans
            (Functor.whiskerRight η (U.mapHomologicalComplex (ComplexShape.up ℤ)))).app S) n := by
  let UF := U.mapHomologicalComplex (ComplexShape.up ℤ)
  let H := HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n
  let ξ := (intervalQuotientNatTrans η).app S
  let ξU := (intervalQuotientNatTrans (Functor.whiskerRight η UF)).app S
  let eH := HomologicalComplex.mapHomologyFunctorIso (c := ComplexShape.up ℤ) n U
  let eF := intervalComplexMapFunctorIso U F S
  let eG := intervalComplexMapFunctorIso U G S
  have he : U.map (HomologicalComplex.homologyMap ξ n) ≫
      (eH.app ((intervalQuotientFunctor G).obj S)).inv =
    (eH.app ((intervalQuotientFunctor F).obj S)).inv ≫ H.map (UF.map ξ) :=
    eH.inv.naturality ξ
  have hq : UF.map ξ ≫ eG.hom = eF.hom ≫ ξU :=
    intervalQuotientFunctorMapIso_naturality UF η S
  have hhq : H.map (UF.map ξ) ≫ H.map eG.hom = H.map eF.hom ≫ H.map ξU :=
    (H.map_comp _ _).symm.trans ((H.congr_map hq).trans (H.map_comp _ _))
  rw [intervalHomologyMapFunctorIso_hom_app, intervalHomologyMapFunctorIso_hom_app]
  change U.map (HomologicalComplex.homologyMap ξ n) ≫
      ((eH.app ((intervalQuotientFunctor G).obj S)).inv ≫ H.map eG.hom) =
    ((eH.app ((intervalQuotientFunctor F).obj S)).inv ≫ H.map eF.hom) ≫ H.map ξU
  calc
    _ = (U.map (HomologicalComplex.homologyMap ξ n) ≫
        (eH.app ((intervalQuotientFunctor G).obj S)).inv) ≫ H.map eG.hom :=
      (Category.assoc _ _ _).symm
    _ = ((eH.app ((intervalQuotientFunctor F).obj S)).inv ≫ H.map (UF.map ξ)) ≫
        H.map eG.hom := congrArg (fun q => q ≫ H.map eG.hom) he
    _ = (eH.app ((intervalQuotientFunctor F).obj S)).inv ≫
        (H.map (UF.map ξ) ≫ H.map eG.hom) := Category.assoc _ _ _
    _ = (eH.app ((intervalQuotientFunctor F).obj S)).inv ≫
        (H.map eF.hom ≫ H.map ξU) :=
      congrArg (fun q => (eH.app ((intervalQuotientFunctor F).obj S)).inv ≫ q) hhq
    _ = _ := (Category.assoc _ _ _).symm

/-- A natural transformation between additive homology-preserving coefficient
functors commutes with the interval cohomology comparisons. The source component is
γ at the original interval cohomology; the target map is cohomology of the quotient
map of the actual mapped chain transformation. -/
@[reassoc]
theorem intervalHomologyMapFunctorIso_naturality_coefficient
    {V : C ⥤ D} [V.Additive] [V.PreservesHomology] (γ : U ⟶ V)
    (F : ι ⥤ CochainComplex C ℤ) (n : ℤ) (S : ComposableArrows ι 1) :
    γ.app (((intervalQuotientFunctor F).obj S).homology n) ≫
        (intervalHomologyMapFunctorIso V F n).hom.app S =
      (intervalHomologyMapFunctorIso U F n).hom.app S ≫
        HomologicalComplex.homologyMap
          ((intervalQuotientNatTrans
            (Functor.whiskerLeft F (NatTrans.mapHomologicalComplex γ
              (ComplexShape.up ℤ)))).app S) n := by
  let H := HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n
  let K := (intervalQuotientFunctor F).obj S
  let eU := (HomologicalComplex.mapHomologyFunctorIso (c := ComplexShape.up ℤ) n U).app K
  let eV := (HomologicalComplex.mapHomologyFunctorIso (c := ComplexShape.up ℤ) n V).app K
  let φ := (NatTrans.mapHomologicalComplex γ (ComplexShape.up ℤ)).app K
  let eF := intervalComplexMapFunctorIso U F S
  let eG := intervalComplexMapFunctorIso V F S
  let ξγ := (intervalQuotientNatTrans
    (Functor.whiskerLeft F (NatTrans.mapHomologicalComplex γ (ComplexShape.up ℤ)))).app S
  have hCan : H.map φ ≫ eV.hom = eU.hom ≫ γ.app (K.homology n) :=
    HomologicalComplex.mapHomologyFunctorIso_naturality_transformation K n U V γ
  have he : γ.app (K.homology n) ≫ eV.inv = eU.inv ≫ H.map φ := by
    apply (cancel_mono eV.hom).1
    calc
      (γ.app (K.homology n) ≫ eV.inv) ≫ eV.hom = γ.app (K.homology n) := by
        rw [Category.assoc, eV.inv_hom_id, Category.comp_id]
      _ = eU.inv ≫ (eU.hom ≫ γ.app (K.homology n)) :=
        (eU.inv_hom_id_assoc _).symm
      _ = eU.inv ≫ (H.map φ ≫ eV.hom) := congrArg (fun q => eU.inv ≫ q) hCan.symm
      _ = (eU.inv ≫ H.map φ) ≫ eV.hom := (Category.assoc _ _ _).symm
  have hq : eF.hom ≫ ξγ = φ ≫ eG.hom :=
    intervalQuotientFunctorMapIso_naturality_coefficient
      (U.mapHomologicalComplex (ComplexShape.up ℤ))
      (NatTrans.mapHomologicalComplex γ (ComplexShape.up ℤ)) F S
  have hhq : H.map eF.hom ≫ H.map ξγ = H.map φ ≫ H.map eG.hom :=
    (H.map_comp _ _).symm.trans ((H.congr_map hq).trans (H.map_comp _ _))
  rw [intervalHomologyMapFunctorIso_hom_app, intervalHomologyMapFunctorIso_hom_app]
  change γ.app (K.homology n) ≫ (eV.inv ≫ H.map eG.hom) =
    (eU.inv ≫ H.map eF.hom) ≫ H.map ξγ
  calc
    _ = (γ.app (K.homology n) ≫ eV.inv) ≫ H.map eG.hom := (Category.assoc _ _ _).symm
    _ = (eU.inv ≫ H.map φ) ≫ H.map eG.hom := congrArg (fun q => q ≫ H.map eG.hom) he
    _ = eU.inv ≫ (H.map φ ≫ H.map eG.hom) := Category.assoc _ _ _
    _ = eU.inv ≫ (H.map eF.hom ≫ H.map ξγ) := congrArg (fun q => eU.inv ≫ q) hhq.symm
    _ = _ := (Category.assoc _ _ _).symm

/-- For a monomorphic cochain diagram and adjacent degrees, the interval homology
comparison commutes with the connecting morphism of its quotient sequence. The
comparison square follows from coefficient change of that sequence and its canonical
quotient-comparison isomorphism. -/
@[reassoc]
theorem intervalHomologyMapFunctorIso_δ (F : ι ⥤ CochainComplex C ℤ)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    (S : ComposableArrows ι 2) (n₀ n₁ : ℤ) (hn : n₀ + 1 = n₁) :
    U.map ((intervalQuotientSequence_shortExact F hF S).δ n₀ n₁ hn) ≫
        (intervalHomologyMapFunctorIso U F n₁).hom.app
          ((functorArrows ι 0 1 2).obj S) =
      (intervalHomologyMapFunctorIso U F n₀).hom.app
          ((functorArrows ι 1 2 2).obj S) ≫
        (intervalQuotientSequence_shortExact
          (F ⋙ U.mapHomologicalComplex (ComplexShape.up ℤ))
          (fun {i j} f => mapMonicComplexDiagram_mono U F hF f) S).δ n₀ n₁ hn := by
  let : PreservesFiniteLimits U := Functor.preservesFiniteLimits_of_preservesHomology U
  let : PreservesFiniteColimits U := Functor.preservesFiniteColimits_of_preservesHomology U
  let UF := U.mapHomologicalComplex (ComplexShape.up ℤ)
  let hS := intervalQuotientSequence_shortExact F hF S
  let hSU := hS.map_of_exact UF
  let hT := intervalQuotientSequence_shortExact (F ⋙ UF)
    (fun {i j} f => mapMonicComplexDiagram_mono U F hF f) S
  let e := intervalQuotientSequenceMapFunctorIso UF F S
  let e₀ := (HomologicalComplex.mapHomologyFunctorIso
    (c := ComplexShape.up ℤ) n₀ U).app (intervalQuotientSequence F S).X₃
  let e₁ := (HomologicalComplex.mapHomologyFunctorIso
    (c := ComplexShape.up ℤ) n₁ U).app (intervalQuotientSequence F S).X₁
  have hMap : U.map (hS.δ n₀ n₁ hn) ≫ e₁.inv =
      e₀.inv ≫ hSU.δ n₀ n₁ hn := by
    have h := hS.delta_mapFunctor U n₀ n₁ hn
    change e₀.inv ≫ hSU.δ n₀ n₁ hn ≫ e₁.hom = U.map (hS.δ n₀ n₁ hn) at h
    calc
      _ = (e₀.inv ≫ hSU.δ n₀ n₁ hn ≫ e₁.hom) ≫ e₁.inv :=
        congrArg (fun q => q ≫ e₁.inv) h.symm
      _ = _ := by rw [Category.assoc, Category.assoc, e₁.hom_inv_id, Category.comp_id]
  have hNat := HomologicalComplex.HomologySequence.δ_naturality
    e.hom hSU hT n₀ n₁ hn
  rw [intervalHomologyMapFunctorIso_hom_app, intervalHomologyMapFunctorIso_hom_app]
  change U.map (hS.δ n₀ n₁ hn) ≫
      (e₁.inv ≫ HomologicalComplex.homologyMap e.hom.τ₁ n₁) =
    (e₀.inv ≫ HomologicalComplex.homologyMap e.hom.τ₃ n₀) ≫ hT.δ n₀ n₁ hn
  calc
    _ = (U.map (hS.δ n₀ n₁ hn) ≫ e₁.inv) ≫
        HomologicalComplex.homologyMap e.hom.τ₁ n₁ := (Category.assoc _ _ _).symm
    _ = (e₀.inv ≫ hSU.δ n₀ n₁ hn) ≫
        HomologicalComplex.homologyMap e.hom.τ₁ n₁ :=
      congrArg (fun q => q ≫ HomologicalComplex.homologyMap e.hom.τ₁ n₁) hMap
    _ = e₀.inv ≫ (hSU.δ n₀ n₁ hn ≫ HomologicalComplex.homologyMap e.hom.τ₁ n₁) :=
      Category.assoc _ _ _
    _ = e₀.inv ≫ (HomologicalComplex.homologyMap e.hom.τ₃ n₀ ≫ hT.δ n₀ n₁ hn) :=
      congrArg (fun q => e₀.inv ≫ q) hNat
    _ = _ := (Category.assoc _ _ _).symm

/-- An additive homology-preserving coefficient functor carries the spectral object
of a monomorphic cochain diagram isomorphically to the spectral object of the mapped
diagram. All interval components are the actual cokernel/homology comparisons, and
the connecting square is derived from the quotient sequences. -/
def ofMonicComplexDiagramMapFunctorIso (F : ι ⥤ CochainComplex C ℤ)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f)) :
    (ofMonicComplexDiagram F hF).mapFunctor U ≅
      ofMonicComplexDiagram (F ⋙ U.mapHomologicalComplex (ComplexShape.up ℤ))
        (fun {i j} f => mapMonicComplexDiagram_mono U F hF f) where
  hom :=
    { hom n := (intervalHomologyMapFunctorIso U F n).hom
      comm := by
        intro n₀ n₁ hn i j k f g
        exact intervalHomologyMapFunctorIso_δ U F hF (mk₂ f g) n₀ n₁ hn }
  inv :=
    { hom n := (intervalHomologyMapFunctorIso U F n).inv
      comm := by
        intro n₀ n₁ hn i j k f g
        let X := ofMonicComplexDiagram F hF
        let Y := ofMonicComplexDiagram
          (F ⋙ U.mapHomologicalComplex (ComplexShape.up ℤ))
          (fun {i j} f => mapMonicComplexDiagram_mono U F hF f)
        have h := intervalHomologyMapFunctorIso_δ U F hF (mk₂ f g) n₀ n₁ hn
        have sq : CommSq ((intervalHomologyMapFunctorIso U F n₀).hom.app (mk₁ g))
            (U.map (X.δ f g n₀ n₁ hn)) (Y.δ f g n₀ n₁ hn)
            ((intervalHomologyMapFunctorIso U F n₁).hom.app (mk₁ f)) := ⟨h.symm⟩
        simpa using sq.horiz_inv.w.symm }
  hom_inv_id := by
    apply Hom.ext
    funext n
    exact (intervalHomologyMapFunctorIso U F n).hom_inv_id
  inv_hom_id := by
    apply Hom.ext
    funext n
    exact (intervalHomologyMapFunctorIso U F n).inv_hom_id

/-- The spectral-object comparison has the prescribed natural interval comparison
as its degree-n component. -/
@[simp]
theorem ofMonicComplexDiagramMapFunctorIso_hom (F : ι ⥤ CochainComplex C ℤ)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f)) (n : ℤ) :
    (ofMonicComplexDiagramMapFunctorIso U F hF).hom.hom n =
      (intervalHomologyMapFunctorIso U F n).hom := rfl

/-- The inverse spectral-object comparison uses the inverse of the same interval
comparison in every degree. -/
@[simp]
theorem ofMonicComplexDiagramMapFunctorIso_inv (F : ι ⥤ CochainComplex C ℤ)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f)) (n : ℤ) :
    (ofMonicComplexDiagramMapFunctorIso U F hF).inv.hom n =
      (intervalHomologyMapFunctorIso U F n).inv := rfl

/-- For an actual natural transformation η of monomorphic cochain diagrams, the
spectral-object coefficient isomorphisms commute with the spectral-object maps
constructed from η and its mapped chain transformation. -/
@[reassoc]
theorem ofMonicComplexDiagramMapFunctorIso_naturality
    {F G : ι ⥤ CochainComplex C ℤ}
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : ι} (f : i ⟶ j), Mono (G.map f)) (η : F ⟶ G) :
    (ofMonicComplexDiagramMap hF hG η).mapFunctor U ≫
        (ofMonicComplexDiagramMapFunctorIso U G hG).hom =
      (ofMonicComplexDiagramMapFunctorIso U F hF).hom ≫
        ofMonicComplexDiagramMap
          (fun {i j} f => mapMonicComplexDiagram_mono U F hF f)
          (fun {i j} f => mapMonicComplexDiagram_mono U G hG f)
          (Functor.whiskerRight η (U.mapHomologicalComplex (ComplexShape.up ℤ))) := by
  apply Hom.ext
  funext n
  ext S
  change U.map (HomologicalComplex.homologyMap ((intervalQuotientNatTrans η).app S) n) ≫
      (intervalHomologyMapFunctorIso U G n).hom.app S =
    (intervalHomologyMapFunctorIso U F n).hom.app S ≫
      HomologicalComplex.homologyMap
        ((intervalQuotientNatTrans
          (Functor.whiskerRight η (U.mapHomologicalComplex (ComplexShape.up ℤ)))).app S) n
  exact intervalHomologyMapFunctorIso_naturality U η n S

/-- The spectral-object comparison is natural in a transformation of exact additive
coefficient functors. The target spectral-object map is constructed from its actual
chain transformation on the monomorphic diagram. -/
@[reassoc]
theorem ofMonicComplexDiagramMapFunctorIso_naturality_coefficient
    {V : C ⥤ D} [V.Additive] [V.PreservesHomology] (γ : U ⟶ V)
    (F : ι ⥤ CochainComplex C ℤ)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f)) :
    (γ.mapSpectralObject ι).app (ofMonicComplexDiagram F hF) ≫
        (ofMonicComplexDiagramMapFunctorIso V F hF).hom =
      (ofMonicComplexDiagramMapFunctorIso U F hF).hom ≫
        ofMonicComplexDiagramMap
          (fun {i j} f => mapMonicComplexDiagram_mono U F hF f)
          (fun {i j} f => mapMonicComplexDiagram_mono V F hF f)
          (Functor.whiskerLeft F (NatTrans.mapHomologicalComplex γ (ComplexShape.up ℤ))) := by
  apply Hom.ext
  funext n
  ext S
  change γ.app (((intervalQuotientFunctor F).obj S).homology n) ≫
      (intervalHomologyMapFunctorIso V F n).hom.app S =
    (intervalHomologyMapFunctorIso U F n).hom.app S ≫
      HomologicalComplex.homologyMap
        ((intervalQuotientNatTrans
          (Functor.whiskerLeft F (NatTrans.mapHomologicalComplex γ
            (ComplexShape.up ℤ)))).app S) n
  exact intervalHomologyMapFunctorIso_naturality_coefficient U γ F n S

end Cochain

end CategoryTheory.Abelian.SpectralObject
