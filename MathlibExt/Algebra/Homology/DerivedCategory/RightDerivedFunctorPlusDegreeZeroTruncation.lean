/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusHorizontalTruncation

/-!
# Degree-zero truncation and the actual right-derived unit

For a connective bounded-below derived object and a left exact additive functor,
the degree-zero vertical truncation map is an isomorphism. Its inverse is the
actual coefficient-normalized derived unit on the zeroth cohomology object,
followed by the image of the canonical upper-truncation inclusion.
-/

@[expose] public section

noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

private theorem singleZeroShiftHomologyIso_eq_refl :
    DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq
        F.rightDerivedFunctorPlus 0 0 0 (zero_add 0) =
      Iso.refl (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D 0) := by
  ext A
  let Φ := F.rightDerivedFunctorPlus
  let H := DerivedCategory.Plus.homologyFunctor D 0
  let X := (DerivedCategory.Plus.singleFunctor C 0).obj A
  let eC : (shiftFunctor (DerivedCategory.Plus C) (0 : ℤ)).obj X ≅ X :=
    (shiftFunctorZero (DerivedCategory.Plus C) ℤ).app X
  let eD : (shiftFunctor (DerivedCategory.Plus D) (0 : ℤ)).obj (Φ.obj X) ≅ Φ.obj X :=
    (shiftFunctorZero (DerivedCategory.Plus D) ℤ).app (Φ.obj X)
  let s : X ⟶ (shiftFunctor (DerivedCategory.Plus C) (0 : ℤ)).obj X :=
    ((DerivedCategory.Plus.singleFunctors C).shiftIso 0 0 0 (zero_add 0)).inv.app A
  let m : Φ.obj ((shiftFunctor (DerivedCategory.Plus C) (0 : ℤ)).obj X) ⟶
      (shiftFunctor (DerivedCategory.Plus D) (0 : ℤ)).obj (Φ.obj X) :=
    (Φ.commShiftIso (0 : ℤ)).hom.app X
  let t : H.obj ((shiftFunctor (DerivedCategory.Plus D) (0 : ℤ)).obj (Φ.obj X)) ⟶
      H.obj (Φ.obj X) := (H.shiftIso (0 : ℤ) 0 0 (zero_add 0)).hom.app (Φ.obj X)
  have hs : s = eC.inv :=
    SingleFunctors.shiftIso_zero_inv_app (DerivedCategory.Plus.singleFunctors C) 0 A
  have hm0 : Φ.commShiftIso (0 : ℤ) = Functor.CommShift.isoZero Φ ℤ :=
    Φ.commShiftIso_zero ℤ
  have hm : m = Φ.map eC.hom ≫ eD.inv :=
    (congrArg (fun e : shiftFunctor (DerivedCategory.Plus C) (0 : ℤ) ⋙ Φ ≅
        Φ ⋙ shiftFunctor (DerivedCategory.Plus D) (0 : ℤ) => e.hom.app X) hm0).trans
      (Functor.CommShift.isoZero_hom_app Φ ℤ X)
  have ht : t = H.map eD.hom := Functor.shiftIso_zero_hom_app H (0 : ℤ) (Φ.obj X)
  have hc : (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq
      Φ 0 0 0 (zero_add 0)).hom.app A = H.map (Φ.map s) ≫ H.map m ≫ t := by
    let S := DerivedCategory.Plus.singleFunctor C 0
    let e := H.shiftIso (0 : ℤ) 0 0 (zero_add 0)
    have hTail :
        (Functor.isoWhiskerLeft S (Functor.isoWhiskerLeft Φ e)).hom.app A =
          e.hom.app (Φ.obj (S.obj A)) := by
      have hOuter := congrArg (fun η => η.app A)
        (Functor.isoWhiskerLeft_hom S (Functor.isoWhiskerLeft Φ e))
      have hInner := congrArg (fun η => η.app (S.obj A))
        (Functor.isoWhiskerLeft_hom Φ e)
      exact hOuter.trans
        ((Functor.whiskerLeft_app S (Functor.isoWhiskerLeft Φ e).hom A).trans
          (hInner.trans (Functor.whiskerLeft_app Φ e.hom (S.obj A))))
    simp only [DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq,
      Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
      NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.comp_map, Functor.comp_obj]
    change H.map (Φ.map s) ≫ H.map m ≫
        (Functor.isoWhiskerLeft S (Functor.isoWhiskerLeft Φ e)).hom.app A =
      H.map (Φ.map s) ≫ H.map m ≫ t
    exact congrArg (fun u => H.map (Φ.map s) ≫ H.map m ≫ u) hTail
  have hp : Φ.map s ≫ m = eD.inv := by
    calc
      _ = Φ.map eC.inv ≫ (Φ.map eC.hom ≫ eD.inv) :=
        congrArg₂ (fun a b => Φ.map a ≫ b) hs hm
      _ = Φ.map (eC.inv ≫ eC.hom) ≫ eD.inv := by
        rw [← Category.assoc, ← Φ.map_comp]
      _ = eD.inv := by rw [eC.inv_hom_id, Φ.map_id, Category.id_comp]
  calc
    _ = H.map (Φ.map s) ≫ H.map m ≫ t := hc
    _ = H.map (Φ.map s ≫ m) ≫ t := (H.map_comp_assoc _ _ _).symm
    _ = H.map eD.inv ≫ t := congrArg (fun a => H.map a ≫ t) hp
    _ = H.map eD.inv ≫ H.map eD.hom := congrArg (fun a => H.map eD.inv ≫ a) ht
    _ = 𝟙 (H.obj (Φ.obj X)) :=
      (H.map_comp eD.inv eD.hom).symm.trans
        ((congrArg (fun a => H.map a) eD.inv_hom_id).trans (H.map_id (Φ.obj X)))

/-- In degree zero the shifted singleton calculation is the actual-unit zero
comparison, under the original functor associator. -/
theorem rightDerivedFunctorPlusSingleHomologyIsoSelf_zero :
    F.rightDerivedFunctorPlusSingleHomologyIsoSelf 0 =
      associator (DerivedCategory.Plus.singleFunctor C 0) F.rightDerivedFunctorPlus
        (DerivedCategory.Plus.homologyFunctor D 0) ≪≫ F.rightDerivedFunctorPlusZeroIso := by
  have hs := singleZeroShiftHomologyIso_eq_refl F
  ext A
  simp [rightDerivedFunctorPlusSingleHomologyIsoSelf,
    rightDerivedFunctorPlusSingleHomologyIsoZero, rightDerivedFunctorPlusSingleZeroIso,
    hs, Category.assoc]

/-- The retained degree-zero singleton comparison inverts the actual native unit. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleUnit_comp_singleHomologyIsoSelf_zero (A : C) :
    (F.rightDerivedFunctorPlusSingleUnit 0).app A ≫
        (F.rightDerivedFunctorPlusSingleHomologyIsoSelf 0).hom.app A = 𝟙 (F.obj A) := by
  rw [F.rightDerivedFunctorPlusSingleHomologyIsoSelf_zero]
  change (F.rightDerivedFunctorPlusSingleUnit 0).app A ≫
    (𝟙 _ ≫ F.rightDerivedFunctorPlusZeroIso.hom.app A) = 𝟙 _
  rw [Category.id_comp]
  exact NatTrans.congr_app (F.rightDerivedFunctorPlusSingleUnit_comp_zeroIso) A

/-- The degree-zero horizontal morphism built from the actual derived unit and
the original connective singleton inclusion. -/
def rightDerivedFunctorPlusHorizontalUnitZero (K : DerivedCategory.Plus C) [K.IsGE 0] :
    F.obj ((DerivedCategory.Plus.homologyFunctor C 0).obj K) ⟶
      (DerivedCategory.Plus.homologyFunctor D 0).obj (F.rightDerivedFunctorPlus.obj K) :=
  (F.rightDerivedFunctorPlusSingleUnit 0).app
      ((DerivedCategory.Plus.homologyFunctor C 0).obj K) ≫
    (DerivedCategory.Plus.homologyFunctor D 0).map
      (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.singleH0Inclusion K))

/-- Naturality of the actual-unit degree-zero horizontal morphism. -/
@[reassoc]
theorem rightDerivedFunctorPlusHorizontalUnitZero_naturality
    {K L : DerivedCategory.Plus C} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) :
    F.map ((DerivedCategory.Plus.homologyFunctor C 0).map f) ≫
        F.rightDerivedFunctorPlusHorizontalUnitZero L =
      F.rightDerivedFunctorPlusHorizontalUnitZero K ≫
        (DerivedCategory.Plus.homologyFunctor D 0).map (F.rightDerivedFunctorPlus.map f) := by
  let P := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0
  let η := F.rightDerivedFunctorPlusSingleUnit 0
  have hη := η.naturality ((DerivedCategory.Plus.homologyFunctor C 0).map f)
  have hI : P.map ((DerivedCategory.Plus.singleFunctor C 0).map
      ((DerivedCategory.Plus.homologyFunctor C 0).map f)) ≫
        P.map (DerivedCategory.Plus.singleH0Inclusion L) =
      P.map (DerivedCategory.Plus.singleH0Inclusion K) ≫ P.map f :=
    (P.map_comp _ _).symm.trans
      ((P.congr_map (DerivedCategory.Plus.singleH0Inclusion_naturality f)).trans (P.map_comp _ _))
  unfold rightDerivedFunctorPlusHorizontalUnitZero
  calc
    _ = (F.map ((DerivedCategory.Plus.homologyFunctor C 0).map f) ≫
        η.app ((DerivedCategory.Plus.homologyFunctor C 0).obj L)) ≫
          P.map (DerivedCategory.Plus.singleH0Inclusion L) := (Category.assoc _ _ _).symm
    _ = (η.app ((DerivedCategory.Plus.homologyFunctor C 0).obj K) ≫
        P.map ((DerivedCategory.Plus.singleFunctor C 0).map
          ((DerivedCategory.Plus.homologyFunctor C 0).map f))) ≫
            P.map (DerivedCategory.Plus.singleH0Inclusion L) :=
      congrArg (fun h => h ≫ P.map (DerivedCategory.Plus.singleH0Inclusion L)) hη
    _ = η.app ((DerivedCategory.Plus.homologyFunctor C 0).obj K) ≫
        (P.map ((DerivedCategory.Plus.singleFunctor C 0).map
          ((DerivedCategory.Plus.homologyFunctor C 0).map f)) ≫
            P.map (DerivedCategory.Plus.singleH0Inclusion L)) := Category.assoc _ _ _
    _ = η.app ((DerivedCategory.Plus.homologyFunctor C 0).obj K) ≫
        (P.map (DerivedCategory.Plus.singleH0Inclusion K) ≫ P.map f) :=
      congrArg (fun h => η.app ((DerivedCategory.Plus.homologyFunctor C 0).obj K) ≫ h) hI
    _ = _ := (Category.assoc _ _ _).symm

/-- The actual-unit horizontal map followed by the actual vertical truncation map
is the identity on the underived zeroth cohomology object. -/
@[reassoc]
theorem rightDerivedFunctorPlusHorizontalUnitZero_comp_verticalEdge
    (K : DerivedCategory.Plus C) [K.IsGE 0] :
    F.rightDerivedFunctorPlusHorizontalUnitZero K ≫ F.rightDerivedFunctorPlusVerticalEdge 0 K =
      𝟙 (F.obj ((DerivedCategory.Plus.homologyFunctor C 0).obj K)) := by
  let P := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let η := (F.rightDerivedFunctorPlusSingleUnit 0).app
    ((DerivedCategory.Plus.homologyFunctor C 0).obj K)
  let e := F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso 0 K
  let s := (F.rightDerivedFunctorPlusSingleHomologyIsoSelf 0).app
    ((DerivedCategory.Plus.homologyFunctor C 0).obj K)
  have hInput : DerivedCategory.Plus.singleH0Inclusion K ≫ (t.truncGEπ 0).app K =
      (DerivedCategory.Plus.homologyToTruncGE (C := C) 0).app K := by
    rw [DerivedCategory.Plus.homologyToTruncGE_app]
    exact DerivedCategory.Plus.singleH0Inclusion_comp_truncGEπ K
  have hMap : P.map (DerivedCategory.Plus.singleH0Inclusion K) ≫
      P.map ((t.truncGEπ 0).app K) = e.hom :=
    (P.map_comp _ _).symm.trans (P.congr_map hInput)
  rw [F.rightDerivedFunctorPlusVerticalEdge_eq]
  change (η ≫ P.map (DerivedCategory.Plus.singleH0Inclusion K)) ≫
      (P.map ((t.truncGEπ 0).app K) ≫ e.inv ≫ s.hom) = 𝟙 _
  calc
    _ = η ≫ (P.map (DerivedCategory.Plus.singleH0Inclusion K) ≫
        P.map ((t.truncGEπ 0).app K)) ≫ e.inv ≫ s.hom := by simp only [Category.assoc]
    _ = η ≫ e.hom ≫ e.inv ≫ s.hom := by rw [hMap]
    _ = η ≫ s.hom := by simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := F.rightDerivedFunctorPlusSingleUnit_comp_singleHomologyIsoSelf_zero _

/-- Connectivity makes the original degree-zero truncation projection invertible;
its derived image and the earned singleton comparisons therefore make the vertical
degree-zero map invertible. -/
instance rightDerivedFunctorPlusVerticalEdge_zero_isIso
    (K : DerivedCategory.Plus C) [K.IsGE 0] :
    IsIso (F.rightDerivedFunctorPlusVerticalEdge 0 K) := by
  letI : IsIso ((DerivedCategory.Plus.TStructure.t.truncGEπ 0).app K) := inferInstance
  rw [F.rightDerivedFunctorPlusVerticalEdge_eq]
  change IsIso ((DerivedCategory.Plus.homologyFunctor D 0).map
    (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncGEπ 0).app K)) ≫ _)
  infer_instance

/-- Degree-zero right-derived cohomology of a connective object is its actual
underived zeroth cohomology, through the original vertical truncation map. -/
def rightDerivedFunctorPlusDegreeZeroIso (K : DerivedCategory.Plus C) [K.IsGE 0] :
    (DerivedCategory.Plus.homologyFunctor D 0).obj (F.rightDerivedFunctorPlus.obj K) ≅
      F.obj ((DerivedCategory.Plus.homologyFunctor C 0).obj K) :=
  asIso (F.rightDerivedFunctorPlusVerticalEdge 0 K)

/-- The inverse degree-zero comparison is the actual native-unit horizontal map. -/
theorem rightDerivedFunctorPlusDegreeZeroIso_inv
    (K : DerivedCategory.Plus C) [K.IsGE 0] :
    (F.rightDerivedFunctorPlusDegreeZeroIso K).inv = F.rightDerivedFunctorPlusHorizontalUnitZero K
      := by
  apply (cancel_mono (F.rightDerivedFunctorPlusVerticalEdge 0 K)).1
  exact (F.rightDerivedFunctorPlusDegreeZeroIso K).inv_hom_id.trans
    (F.rightDerivedFunctorPlusHorizontalUnitZero_comp_verticalEdge K).symm

/-- The actual vertical map followed by the actual native-unit horizontal map is
the identity on the original derived cohomology object. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalEdge_comp_horizontalUnitZero
    (K : DerivedCategory.Plus C) [K.IsGE 0] :
    F.rightDerivedFunctorPlusVerticalEdge 0 K ≫ F.rightDerivedFunctorPlusHorizontalUnitZero K =
      𝟙 ((DerivedCategory.Plus.homologyFunctor D 0).obj (F.rightDerivedFunctorPlus.obj K)) := by
  rw [← F.rightDerivedFunctorPlusDegreeZeroIso_inv K]
  exact (F.rightDerivedFunctorPlusDegreeZeroIso K).hom_inv_id

end CategoryTheory.Functor
