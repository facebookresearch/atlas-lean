/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda

/-!
# Source naturality of the right-derived Hom reader

Precomposition by f:X'→X maps Hom_C(X,I) to Hom_C(X',I) for an injective
resolution I of Y. The cocycle map commutes with the quotient to Ext by
the source naturality of resolution classes. Consequently the balanced
comparison RⁿHom_C(X,-) ≅ Extⁿ_C(X,-) is natural in X as well as Y.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.DerivedCoyoneda

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C]
  {X X' Y : C} (f : X' ⟶ X) (R : InjectiveResolution Y) (n : ℕ)

/-- Precomposition preserves the cocycle condition on a supplied injective resolution. -/
def sourceCyclesMap : cocyclesObj X R n ⟶ cocyclesObj X' R n :=
  AddCommGrpCat.ofHom
    { toFun c := ⟨f ≫ c.val, by
        change (f ≫ c.val) ≫ R.cocomplex.d n (n + 1) = 0
        rw [Category.assoc, c.property, comp_zero]⟩
      map_zero' := by apply Subtype.ext; exact comp_zero
      map_add' a b := by apply Subtype.ext; exact Preadditive.comp_add _ _ _ }

private abbrev sourceComplexMap :=
  (NatTrans.mapHomologicalComplex (preadditiveCoyoneda.map f.op) (.up ℕ)).app R.cocomplex

private abbrev sourceShortMap :=
  (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{v} (.up ℕ) n).map
    (sourceComplexMap f R)

private theorem sourceCyclesMap_commi :
    sourceCyclesMap f R n ≫ (homologyDataExt X' R n).i =
      (homologyDataExt X R n).i ≫ (sourceShortMap f R n).τ₂ := by
  apply AddCommGrpCat.ext
  intro c
  rfl

/-- The source cocycle map and the source Ext map form a map of the existing
left-homology data, without rebuilding the Ext cokernel computation. -/
def sourceHomologyMapData :
    ShortComplex.LeftHomologyMapData (sourceShortMap f R n)
      (homologyDataExt X R n) (homologyDataExt X' R n) where
  φK := sourceCyclesMap f R n
  φH := ((Abelian.extFunctor n).map f.op).app Y
  commi := sourceCyclesMap_commi f R n
  commf' := by
    have h1 : (homologyDataExt X R n).f' ≫ (homologyDataExt X R n).i =
        ((mappedCocomplex X R).sc n).f := ShortComplex.LeftHomologyData.f'_i _
    have h2 : (homologyDataExt X' R n).f' ≫ (homologyDataExt X' R n).i =
        ((mappedCocomplex X' R).sc n).f := ShortComplex.LeftHomologyData.f'_i _
    letI : Mono (homologyDataExt X' R n).i :=
      ⟨fun _ _ => Fork.IsLimit.hom_ext (cocycleIsKernel X' R n)⟩
    apply (cancel_mono (homologyDataExt X' R n).i).1
    calc
      _ = (homologyDataExt X R n).f' ≫
          (sourceCyclesMap f R n ≫ (homologyDataExt X' R n).i) := Category.assoc _ _ _
      _ = (homologyDataExt X R n).f' ≫
          ((homologyDataExt X R n).i ≫ (sourceShortMap f R n).τ₂) :=
        congrArg (fun g => (homologyDataExt X R n).f' ≫ g) (sourceCyclesMap_commi f R n)
      _ = ((mappedCocomplex X R).sc n).f ≫ (sourceShortMap f R n).τ₂ :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (fun g => g ≫ (sourceShortMap f R n).τ₂) h1)
      _ = (sourceShortMap f R n).τ₁ ≫ ((mappedCocomplex X' R).sc n).f :=
        (sourceShortMap f R n).comm₁₂.symm
      _ = (sourceShortMap f R n).τ₁ ≫
          ((homologyDataExt X' R n).f' ≫ (homologyDataExt X' R n).i) :=
        congrArg (fun g => (sourceShortMap f R n).τ₁ ≫ g) h2.symm
      _ = _ := (Category.assoc _ _ _).symm
  commπ := by
    apply AddCommGrpCat.ext
    intro c
    exact R.mk₀_comp_extMk c.val (n + 1) rfl c.property f

/-- The existing resolution Hom reader commutes with the source Hom map and
the source action of Ext in every nonnegative degree. -/
theorem sourceHomology_reader :
    HomologicalComplex.homologyMap (sourceComplexMap f R) n ≫
        (homologyDataExt X' R n).homologyIso.hom =
      (homologyDataExt X R n).homologyIso.hom ≫ ((Abelian.extFunctor n).map f.op).app Y :=
  ShortComplex.LeftHomologyMapData.homologyMap_comm (sourceShortMap f R n)
    (sourceHomologyMapData f R n)

variable [HasInjectiveResolutions C]

/-- The balanced right-derived Hom comparison is contravariantly natural
in its source object. Its coefficient naturality is the existing comparison law. -/
@[reassoc]
theorem rightDerivedCoyonedaIsoExtFunctorObj_source_naturality (f : X' ⟶ X) (n : ℕ) :
    (NatTrans.rightDerived (preadditiveCoyoneda.map f.op) n) ≫
        (Abelian.rightDerivedCoyonedaIsoExtFunctorObj X' n).hom =
      (Abelian.rightDerivedCoyonedaIsoExtFunctorObj X n).hom ≫
        (Abelian.extFunctor n).map f.op := by
  ext Y
  let R := injectiveResolution Y
  let F := preadditiveCoyoneda.obj (Opposite.op X)
  let F' := preadditiveCoyoneda.obj (Opposite.op X')
  let τ := preadditiveCoyoneda.map f.op
  let A := R.isoRightDerivedObj F n
  let B := R.isoRightDerivedObj F' n
  have ht : (NatTrans.rightDerived τ n).app Y =
      A.hom ≫ HomologicalComplex.homologyMap (sourceComplexMap f R) n ≫ B.inv :=
    NatTrans.rightDerived_app_eq τ R n
  change (NatTrans.rightDerived τ n).app Y ≫
      (B.hom ≫ (homologyDataExt X' R n).homologyIso.hom) =
    (A.hom ≫ (homologyDataExt X R n).homologyIso.hom) ≫
      ((Abelian.extFunctor n).map f.op).app Y
  rw [ht]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (fun g => A.hom ≫ g) (sourceHomology_reader f R n)

end CategoryTheory.DerivedCoyoneda
