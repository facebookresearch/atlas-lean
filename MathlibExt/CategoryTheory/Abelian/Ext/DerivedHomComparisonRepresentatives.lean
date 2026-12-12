/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedHomComparison
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ResolutionPostcomposition
public import MathlibExt.Algebra.Homology.ShortComplex.Ab

/-!
# Actual resolution classes under the derived Hom comparison

The ordinary natural Hom representation sends a closed resolution map to a section cycle.
The raw derived comparison sends its Ext class to the native derived class of that cycle.
All universe lifts and resolution/homology comparisons are constructed native data.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
universe w v u

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{w} C]

/-- The native derived class of a cycle in a positive injective-resolution section complex. -/
def resolvedPositiveCycleClass (G : C ⥤ AddCommGrpCat.{w}) [G.Additive] (Q : C) (n : ℕ)
    (z : (((G.mapHomologicalComplex (.up ℕ)).obj
      (injectiveResolution Q).cocomplex).sc' n (n + 1) (n + 2)).g.hom.ker) :
    (G.rightDerived (n + 1)).obj Q :=
  let R := injectiveResolution Q
  let K := (G.mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  (R.isoRightDerivedObj G (n + 1)).inv
    ((ShortComplex.homologyMapIso (K.isoSc' n (n + 1) (n + 2)
      (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n + 1)))).inv
        ((K.sc' n (n + 1) (n + 2)).homologyπ
          ((K.sc' n (n + 1) (n + 2)).abCyclesIso.inv z)))

/-- The raw Hom-derived comparison preserves every actual closed resolution representative. -/
theorem derivedHomAddEquivOfHomEquiv_extMk
    (Z : C) (G : C ⥤ AddCommGrpCat.{w}) [G.Additive]
    (a : ∀ Y : C, (Z ⟶ Y) ≃+ G.obj Y)
    (ha : ∀ {Y Y' : C} (g : Y ⟶ Y') (f : Z ⟶ Y),
      a Y' (f ≫ g) = G.map g (a Y f)) (Q : C) (n : ℕ)
    (f : Z ⟶ (injectiveResolution Q).cocomplex.X (n + 1))
    (hf : f ≫ (injectiveResolution Q).cocomplex.d (n + 1) (n + 2) = 0)
    (z : (((G.mapHomologicalComplex (.up ℕ)).obj
      (injectiveResolution Q).cocomplex).sc' n (n + 1) (n + 2)).g.hom.ker)
    (hz : z.val = a ((injectiveResolution Q).cocomplex.X (n + 1)) f) :
    derivedHomAddEquivOfHomEquiv Z G a ha Q (n + 1)
        ((injectiveResolution Q).extMk.{w, v, u} f (n + 2) rfl hf) =
      resolvedPositiveCycleClass G Q n z := by
  letI : HasExt.{v} C := hasExt_of_enoughInjectives C
  letI : HasDerivedCategory.{max u v} C := HasDerivedCategory.standard C
  let R := injectiveResolution Q
  let q := n + 1
  let P : C ⥤ AddCommGrpCat.{v} := preadditiveCoyoneda.obj (op Z)
  let U : AddCommGrpCat.{v} ⥤ AddCommGrpCat.{max v w} := AddCommGrpCat.uliftFunctor.{w, v}
  let V : AddCommGrpCat.{w} ⥤ AddCommGrpCat.{max v w} := AddCommGrpCat.uliftFunctor.{v, w}
  let KP : CochainComplex AddCommGrpCat.{v} ℕ := (P.mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let KG : CochainComplex AddCommGrpCat.{w} ℕ := (G.mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let KT : CochainComplex AddCommGrpCat.{max v w} ℕ :=
    ((P ⋙ U).mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let SP := KP.sc q
  let T := KT.sc q
  let S := KG.sc q
  let S' := KG.sc' n (n + 1) (n + 2)
  let E : S ≅ S' := KG.isoSc' n (n + 1) (n + 2)
    (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n + 1))
  let hP : SP.LeftHomologyData := DerivedCoyoneda.homologyDataExt Z R q
  let c : hP.K := ⟨f, hf⟩
  let hT : T.LeftHomologyData := hP.map U
  let cT : hT.K := ULift.up c
  let xP : SP.homology := SP.homologyπ (hP.cyclesIso.inv c)
  let xT : T.homology := T.homologyπ (hT.cyclesIso.inv cT)
  let BP := SP.mapHomologyIso U
  have hxP : xP = hP.homologyIso.inv (hP.π c) :=
    (ConcreteCategory.congr_hom hP.π_comp_homologyIso_inv c).symm
  have hxT : xT = hT.homologyIso.inv (hT.π cT) :=
    (ConcreteCategory.congr_hom hT.π_comp_homologyIso_inv cT).symm
  have hBP : BP.hom xT = ULift.up xP := by
    rw [hxT, hP.mapHomologyIso_eq U]
    change U.map hP.homologyIso.inv
      (hT.homologyIso.hom (hT.homologyIso.inv (hT.π cT))) = ULift.up xP
    have hCancel := ConcreteCategory.congr_hom hT.homologyIso.inv_hom_id (hT.π cT)
    calc
      _ = U.map hP.homologyIso.inv (hT.π cT) := congrArg (U.map hP.homologyIso.inv) hCancel
      _ = ULift.up xP := congrArg ULift.up hxP.symm
  have hBPInv : BP.inv (ULift.up xP) = xT :=
    (congrArg BP.inv hBP).symm.trans (ConcreteCategory.congr_hom BP.hom_inv_id xT)
  let α := homRepresentationUliftIso Z G a ha
  let β : KT ⟶ ((G ⋙ V).mapHomologicalComplex (.up ℕ)).obj R.cocomplex :=
    (NatTrans.mapHomologicalComplex α.hom (.up ℕ)).app R.cocomplex
  let φ : T ⟶ S.map V :=
    (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{max v w} (.up ℕ) q).map β
  let Hβ := HomologicalComplex.homologyMap β q
  let BG := S.mapHomologyIso V
  obtain ⟨z₀, hvalue, hclass⟩ := ShortComplex.ab_cycle_transport_inv E z
  change z₀.val = z.val at hvalue
  have hmiddle : φ.τ₂ (hT.i cT) = ULift.up z₀.val := by
    change ULift.up (a (R.cocomplex.X q) f) = ULift.up z₀.val
    exact congrArg ULift.up (hz.symm.trans hvalue.symm)
  have htransport : BG.hom (Hβ xT) = ULift.up (S.homologyπ (S.abCyclesIso.inv z₀)) :=
    ShortComplex.ulift_homologyMap_eq_of_middle_eq S T hT φ cT z₀ hmiddle
  have hphysical : BG.hom (Hβ xT) =
      ULift.up ((ShortComplex.homologyMapIso E).inv (S'.homologyπ (S'.abCyclesIso.inv z))) :=
    htransport.trans (congrArg (fun x : S.homology => (ULift.up x : V.obj S.homology)) hclass)
  let d := rightDerivedCoyonedaIsoExtFunctorObj Z q
  let p := P.rightDerivedCompIso U q
  let b := Functor.rightDerivedIsoOfNatIso α q
  let g := G.rightDerivedCompIso V q
  let e := derivedHomIso Z G α q
  let l := derivedHomUliftIso Z G α q
  let ξ : Ext.{w} Z Q q := R.extMk f (n + 2) rfl hf
  let ξv : Ext.{v} Z Q q := R.extMk f (n + 2) rfl hf
  have hsize : (Ext.uliftSizeIso.{w, v, v, u} Z q).hom.app Q (ULift.up ξ) = ULift.up ξv := by
    change ULift.up (Ext.sizeEquiv.{max u v, w, v, v, u} Z Q q ξ) = ULift.up ξv
    exact congrArg ULift.up (R.extMk_sizeEquiv f (n + 2) rfl hf)
  have hCoyoneda : U.map (d.inv.app Q) (ULift.up ξv) =
      U.map (R.isoRightDerivedObj P q).inv (ULift.up xP) := by
    change ULift.up (d.inv.app Q ξv) = ULift.up ((R.isoRightDerivedObj P q).inv xP)
    exact congrArg ULift.up (rightDerivedCoyonedaIsoExtFunctorObj_inv_extMk Z Q q f hf)
  have hPComp : p.inv.app Q (U.map (R.isoRightDerivedObj P q).inv (ULift.up xP)) =
      (R.isoRightDerivedObj (P ⋙ U) q).inv xT := by
    have h := ConcreteCategory.congr_hom
      (Functor.rightDerivedCompIso_inv_app_resolution P U R q) (ULift.up xP)
    change p.inv.app Q (U.map (R.isoRightDerivedObj P q).inv (ULift.up xP)) =
      (R.isoRightDerivedObj (P ⋙ U) q).inv (BP.inv (ULift.up xP)) at h
    exact h.trans (congrArg (R.isoRightDerivedObj (P ⋙ U) q).inv hBPInv)
  have hGComp : g.hom.app Q (b.hom.app Q ((R.isoRightDerivedObj (P ⋙ U) q).inv xT)) =
      V.map (R.isoRightDerivedObj G q).inv (BG.hom (Hβ xT)) :=
    ConcreteCategory.congr_hom
      (Functor.rightDerivedCompIso_hom_naturality_functor G V (P ⋙ U) α.hom Q q) xT
  have hrecover := ConcreteCategory.congr_hom (derivedHomIso_hom_app_map Z G α q Q) (ULift.up ξ)
  have h : ULift.up (e.hom.app Q ξ) = ULift.up (resolvedPositiveCycleClass G Q n z) := by
    change V.map (e.hom.app Q) (ULift.up ξ) = ULift.up (resolvedPositiveCycleClass G Q n z)
    calc
      _ = l.hom.app Q (ULift.up ξ) := hrecover
      _ = g.hom.app Q (b.hom.app Q (p.inv.app Q (U.map (d.inv.app Q)
          ((Ext.uliftSizeIso.{w, v, v, u} Z q).hom.app Q (ULift.up ξ))))) := rfl
      _ = g.hom.app Q (b.hom.app Q (p.inv.app Q
          (U.map (R.isoRightDerivedObj P q).inv (ULift.up xP)))) := by rw [hsize, hCoyoneda]
      _ = g.hom.app Q (b.hom.app Q ((R.isoRightDerivedObj (P ⋙ U) q).inv xT)) := by rw [hPComp]
      _ = V.map (R.isoRightDerivedObj G q).inv (BG.hom (Hβ xT)) := hGComp
      _ = V.map (R.isoRightDerivedObj G q).inv
          (ULift.up ((ShortComplex.homologyMapIso E).inv
            (S'.homologyπ (S'.abCyclesIso.inv z)))) := congrArg (V.map (R.isoRightDerivedObj G q).inv) hphysical
      _ = _ := rfl
  exact congrArg ULift.down h

end CategoryTheory.Abelian
