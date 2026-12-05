/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Authors: @toskua, Avocado
module
public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda
public import MathlibExt.CategoryTheory.Abelian.RightDerived.DeltaFunctor
public import MathlibExt.CategoryTheory.Abelian.RightDerived.HorseshoeComparison
public import MathlibExt.CategoryTheory.Abelian.RightDerived.HorseshoeExtBoundary

@[expose] public section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace CategoryTheory.DerivedCoyoneda
variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasInjectiveResolutions C] [HasExt.{v} C]
variable {S : ShortComplex C} {hS : S.ShortExact}

omit [HasInjectiveResolutions C] in
/-- Let `C` be abelian with hom-set universe `v` and Ext in universe `v`.
For short exact `S : X₁ → X₂ → X₃`, supplied injective horseshoe data `H`, and `Z : C`, the
boundary on `Hom(Z,H)` corresponds, under the resolution cohomology-to-Ext comparisons, to
composition `Ext^q(Z,X₃) → Ext^(q+1)(Z,X₁)` with the extension class of `S`. -/
theorem original_coyoneda_horseshoe_delta (Z : C)
    (H : Functor.RightDerived.HorseshoeData S hS) (q : ℕ) :
    (H.mapped_shortExact (preadditiveCoyoneda.obj (op Z))).δ q (q + 1) rfl ≫
        (homologyDataExt Z H.res₁ (q + 1)).homologyIso.hom =
      (homologyDataExt Z H.res₃ q).homologyIso.hom ≫
        AddCommGrpCat.ofHom (hS.extClass.postcomp Z (by omega)) := by
  let := HasDerivedCategory.standard C
  let E₃ := homologyDataExt Z H.res₃ q
  apply (cancel_epi ((mappedCocomplex Z H.res₃).sc q).homologyπ).mp
  apply (cancel_epi E₃.cyclesIso.inv).mp
  apply AddCommGrpCat.ext
  intro c
  have hc := H.extMk_original_boundary q c.val c.property
  have hd := H.mapped_delta_cycles (preadditiveCoyoneda.obj (op Z)) q
  have hπ := E₃.homologyπ_comp_homologyIso_hom
  have hπ₃ : E₃.cyclesIso.inv ≫ ((mappedCocomplex Z H.res₃).sc q).homologyπ ≫
      E₃.homologyIso.hom = E₃.π := by
    exact (congrArg (fun t => E₃.cyclesIso.inv ≫ t)
      E₃.homologyπ_comp_homologyIso_hom).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun t => t ≫ E₃.π) E₃.cyclesIso.inv_hom_id).trans (Category.id_comp _)))
  rw [reassoc_of% hπ₃]
  simp only [ConcreteCategory.comp_apply]
  change (homologyDataExt Z H.res₁ (q + 1)).homologyIso.hom
      ((H.mapped_shortExact (preadditiveCoyoneda.obj (op Z))).δ q (q + 1) rfl
        ((mappedCocomplex Z H.res₃).homologyπ q (E₃.cyclesIso.inv c))) =
    (H.res₃.extMk c.val (q + 1) rfl c.property).comp hS.extClass rfl
  rw [hc]
  have hh := ConcreteCategory.congr_hom
    (congrArg (fun t => E₃.cyclesIso.inv ≫ t ≫
      (homologyDataExt Z H.res₁ (q + 1)).homologyIso.hom) hd) c
  simp only [ConcreteCategory.comp_apply] at hh
  refine hh.trans ?_
  let E₁ := homologyDataExt Z H.res₁ (q + 1)
  have he := E₁.homologyπ_comp_homologyIso_hom
  have hec := ConcreteCategory.congr_hom he
    (((H.mapped (preadditiveCoyoneda.obj (op Z))).X₁.liftCycles
      (HomologicalComplex.splitConnectingRepresentative (H.mapped (preadditiveCoyoneda.obj (op Z)))
        (H.mappedSplitting (preadditiveCoyoneda.obj (op Z))) q
        ((H.mapped (preadditiveCoyoneda.obj (op Z))).X₃.iCycles q))
      (q + 2) (ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl))
      (HomologicalComplex.splitConnectingRepresentative_cycle
        (H.mapped (preadditiveCoyoneda.obj (op Z)))
        (H.mappedSplitting (preadditiveCoyoneda.obj (op Z))) q
        ((H.mapped (preadditiveCoyoneda.obj (op Z))).X₃.iCycles q)
        ((H.mapped (preadditiveCoyoneda.obj (op Z))).X₃.iCycles_d q (q + 1))))
      (E₃.cyclesIso.inv c))
  simp only [ConcreteCategory.comp_apply] at hec
  refine hec.trans ?_
  let c₁ : E₁.K := ⟨H.originalConnectingRepresentative q c.val,
    H.originalConnectingRepresentative_cycle q c.val c.property⟩
  change E₁.π _ = E₁.π c₁
  apply congrArg E₁.π
  apply Subtype.ext
  have hv := ConcreteCategory.congr_hom E₁.cyclesIso_hom_comp_i
    (((H.mapped (preadditiveCoyoneda.obj (op Z))).X₁.liftCycles
      (HomologicalComplex.splitConnectingRepresentative (H.mapped (preadditiveCoyoneda.obj (op Z)))
        (H.mappedSplitting (preadditiveCoyoneda.obj (op Z))) q
        ((H.mapped (preadditiveCoyoneda.obj (op Z))).X₃.iCycles q))
      (q + 2) (ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl))
      (HomologicalComplex.splitConnectingRepresentative_cycle
        (H.mapped (preadditiveCoyoneda.obj (op Z)))
        (H.mappedSplitting (preadditiveCoyoneda.obj (op Z))) q
        ((H.mapped (preadditiveCoyoneda.obj (op Z))).X₃.iCycles q)
        ((H.mapped (preadditiveCoyoneda.obj (op Z))).X₃.iCycles_d q (q + 1))))
      (E₃.cyclesIso.inv c))
  simp only [ConcreteCategory.comp_apply] at hv
  change _ = ((H.mapped (preadditiveCoyoneda.obj (op Z))).X₁.iCycles (q + 1)) _ at hv
  change ((E₁.cyclesIso.hom
    (((H.mapped (preadditiveCoyoneda.obj (op Z))).X₁.liftCycles
      (HomologicalComplex.splitConnectingRepresentative (H.mapped (preadditiveCoyoneda.obj (op Z)))
        (H.mappedSplitting (preadditiveCoyoneda.obj (op Z))) q
        ((H.mapped (preadditiveCoyoneda.obj (op Z))).X₃.iCycles q))
      (q + 2) (ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)) _)
      (E₃.cyclesIso.inv c))).val) = _
  refine hv.trans ?_
  have hl := ConcreteCategory.congr_hom
    ((H.mapped (preadditiveCoyoneda.obj (op Z))).X₁.liftCycles_i
      (HomologicalComplex.splitConnectingRepresentative (H.mapped (preadditiveCoyoneda.obj (op Z)))
        (H.mappedSplitting (preadditiveCoyoneda.obj (op Z))) q
        ((H.mapped (preadditiveCoyoneda.obj (op Z))).X₃.iCycles q))
      (q + 2) (ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl))
      (HomologicalComplex.splitConnectingRepresentative_cycle
        (H.mapped (preadditiveCoyoneda.obj (op Z)))
        (H.mappedSplitting (preadditiveCoyoneda.obj (op Z))) q
        ((H.mapped (preadditiveCoyoneda.obj (op Z))).X₃.iCycles q)
        ((H.mapped (preadditiveCoyoneda.obj (op Z))).X₃.iCycles_d q (q + 1))))
      (E₃.cyclesIso.inv c)
  simp only [ConcreteCategory.comp_apply] at hl
  refine hl.trans ?_
  have h₃ := ConcreteCategory.congr_hom E₃.cyclesIso_inv_comp_iCycles c
  simp only [ConcreteCategory.comp_apply] at h₃
  change ((((H.mapped (preadditiveCoyoneda.obj (op Z))).X₃.iCycles q
      (E₃.cyclesIso.inv c)) ≫ (H.split q).s) ≫ H.res₂.cocomplex.d q (q + 1)) ≫
        (H.split (q + 1)).r = _
  have hv₃ : (H.mapped (preadditiveCoyoneda.obj (op Z))).X₃.iCycles q
      (E₃.cyclesIso.inv c) = c.val := h₃
  dsimp only [c₁, Functor.RightDerived.HorseshoeData.originalConnectingRepresentative]
  rw [hv₃]
  simp only [Category.assoc]

end CategoryTheory.DerivedCoyoneda

end

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace CategoryTheory.DerivedCoyoneda
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C] [HasInjectiveResolutions C]
variable {S : ShortComplex C} {hS : S.ShortExact}

/-- Let `C` be abelian with hom-set universe `v`, injective resolutions, and Ext in universe `v`.
For `Z,Y : C` and an injective resolution `I` of `Y`, its cohomology-to-Ext comparison gives the
additive-group isomorphism `R^qHom(Z,-)(Y) ≅ Ext^q(Z,Y)`. -/
def chosenCoyonedaExtIso (Z : C) {Y : C} (R : InjectiveResolution Y) (q : ℕ) :
    ((preadditiveCoyoneda.obj (op Z)).rightDerived q).obj Y ≅
      AddCommGrpCat.of (Abelian.Ext.{v} Z Y q) :=
  R.isoRightDerivedObj (preadditiveCoyoneda.obj (op Z)) q ≪≫
    (homologyDataExt Z R q).homologyIso

/-- Let `C` be abelian with hom-set universe `v`, injective resolutions, and Ext in universe `v`.
For short exact `S`, compatible injective horseshoe data `H`, and `Z : C`, its derived Coyoneda
boundary commutes with the supplied resolution Ext comparisons and postcomposition with the
Yoneda class of `S`. -/
theorem chosenCoyonedaExtIso_delta (Z : C)
    (H : Functor.RightDerived.HorseshoeData S hS) (q : ℕ) :
    H.delta (preadditiveCoyoneda.obj (op Z)) q (q + 1) rfl ≫
      (chosenCoyonedaExtIso Z H.res₁ (q + 1)).hom =
    (chosenCoyonedaExtIso Z H.res₃ q).hom ≫
      AddCommGrpCat.ofHom (hS.extClass.postcomp Z (by omega)) := by
  let F := preadditiveCoyoneda.obj (op Z)
  let e₁ := H.res₁.isoRightDerivedObj F (q + 1)
  let e₃ := H.res₃.isoRightDerivedObj F q
  let k₁ := (homologyDataExt Z H.res₁ (q + 1)).homologyIso
  let k₃ := (homologyDataExt Z H.res₃ q).homologyIso
  let d := (H.mapped_shortExact F).δ q (q + 1) rfl
  let p : AddCommGrpCat.of (Abelian.Ext.{v} Z S.X₃ q) ⟶
      AddCommGrpCat.of (Abelian.Ext.{v} Z S.X₁ (q + 1)) :=
    AddCommGrpCat.ofHom (hS.extClass.postcomp Z (by omega))
  have hd : d ≫ k₁.hom = k₃.hom ≫ p :=
    original_coyoneda_horseshoe_delta Z H q
  have hc : e₁.inv ≫ e₁.hom ≫ k₁.hom = k₁.hom :=
    Iso.inv_hom_id_assoc e₁ k₁.hom
  change (e₃.hom ≫ d ≫ e₁.inv) ≫ (e₁.hom ≫ k₁.hom) =
    (e₃.hom ≫ k₃.hom) ≫ p
  calc
    _ = e₃.hom ≫ d ≫ k₁.hom := by
      simp only [Category.assoc]
      exact congrArg (fun t => e₃.hom ≫ d ≫ t) hc
    _ = e₃.hom ≫ (k₃.hom ≫ p) := congrArg (fun t => e₃.hom ≫ t) hd
    _ = _ := (Category.assoc _ _ _).symm

end CategoryTheory.DerivedCoyoneda

end

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace CategoryTheory.DerivedCoyoneda
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C]
variable [HasInjectiveResolutions C]

/-- Let `C` be abelian with hom-set universe `v`, injective resolutions, and Ext in universe `v`.
The canonical functor comparison at `Y` is the comparison `R^qHom(Z,-)(Y) ≅ Ext^q(Z,Y)` computed
from the chosen injective resolution of `Y`. -/
theorem canonicalCoyonedaExtIso_app (Z Y : C) (q : ℕ) :
    (Abelian.rightDerivedCoyonedaIsoExtFunctorObj Z q).app Y =
      chosenCoyonedaExtIso Z (injectiveResolution Y) q := by
  apply Iso.ext
  apply AddCommGrpCat.hom_ext
  ext x
  rfl

/-- Let `C` be abelian with hom-set universe `v`, injective resolutions, and Ext in universe `v`.
For short exact `S : X₁ → X₂ → X₃` and `Z : C`, the canonical derived Coyoneda-to-Ext
comparisons take the connecting map from degree `q` at `X₃` to degree `q+1` at `X₁` to
postcomposition with the extension class of `S`. -/
theorem canonicalCoyonedaExtIso_connecting (Z : C) (q : ℕ)
    (S : ShortComplex C) (hS : S.ShortExact) :
    (Functor.rightDerivedConnecting (preadditiveCoyoneda.obj (op Z)) q).app ⟨S, hS⟩ ≫
      ((Abelian.rightDerivedCoyonedaIsoExtFunctorObj Z (q + 1)).app S.X₁).hom =
    ((Abelian.rightDerivedCoyonedaIsoExtFunctorObj Z q).app S.X₃).hom ≫
      AddCommGrpCat.ofHom (hS.extClass.postcomp Z (by omega)) := by
  let H := Functor.RightDerived.HorseshoeData.ofEndpoints S hS
    (injectiveResolution S.X₁) (injectiveResolution S.X₃)
  have h := chosenCoyonedaExtIso_delta Z H q
  rw [canonicalCoyonedaExtIso_app, canonicalCoyonedaExtIso_app,
    Functor.RightDerived.rightDerivedConnecting_eq_endpoints
      (preadditiveCoyoneda.obj (op Z)) q S hS
      (injectiveResolution S.X₁) (injectiveResolution S.X₃),
    RightDerivedDelta.RDdelta_eq_ofEndpoints]
  exact h

end CategoryTheory.DerivedCoyoneda

end
