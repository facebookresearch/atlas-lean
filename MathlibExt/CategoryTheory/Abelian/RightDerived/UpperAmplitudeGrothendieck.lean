/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.UpperAmplitude
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedCochainHomotopyComparison
public import Mathlib.CategoryTheory.EssentialImage

/-!
# Upper amplitude of total right derivation from a Grothendieck category

Let F be additive with Grothendieck abelian source. If its ordinary right
derived functors vanish above d, its native total right derived functor sends
an arbitrary object with cohomology at most b to one with cohomology at most
b+d. There is no lower bound on the object.

The functorial K-injective resolution has injective terms. Its original
right-derived unit computes the comparison with the termwise image. This
uses the Grothendieck structure of the source category, without requiring
an essentially small site presenting it. The same computing unit agrees
with the native cochain unit through the established cochain-homotopy
comparison.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD wC wD wG

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- The original homotopy-derived unit computes the termwise image of a
K-injective complex, in the original cochain localization coordinates. -/
theorem isIso_cochainUnitOfHomotopy_totalRightDerived_of_isKInjective
    (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsIso ((F.cochainUnitOfHomotopy
      ((F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
        DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)))
      ((F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
        DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)))).app I) := by
  let G := F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
  let T := G.totalRightDerived DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))
  let α := G.totalRightDerivedUnit DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))
  haveI : IsIso (α.app ((HomotopyCategory.quotient C (.up ℤ)).obj I)) :=
    G.isIso_rightDerivedUnit_app_of_isKInjective DerivedCategory.Qh T α I
  rw [cochainUnitOfHomotopy_app]
  infer_instance

/-- The same computation uses the original native cochain unit followed by
its canonical comparison with homotopy right derivation. -/
theorem isIso_rightDerivedFunctorCochainUnit_comp_homotopyIso_of_isKInjective
    (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsIso (F.rightDerivedFunctorCochainUnit.app I ≫
      F.rightDerivedFunctorCochainHomotopyIso.hom.app (DerivedCategory.Q.obj I)) := by
  have h := NatTrans.congr_app F.rightDerivedFunctorCochainHomotopyIso_unit I
  simp only [NatTrans.comp_app, whiskerLeft_app] at h
  rw [h]
  exact F.isIso_cochainUnitOfHomotopy_totalRightDerived_of_isKInjective I

private theorem isLE_totalRightDerived_homotopy_Q_obj_of_vanishesAbove
    (d : ℕ) (hF : FunctorFamily.VanishesAbove F.rightDerived d)
    (K : CochainComplex C ℤ) (b : ℤ) (hK : (DerivedCategory.Q.obj K).IsLE b) :
    (((F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))).obj
        (DerivedCategory.Q.obj K)).IsLE (b + (d : ℤ)) := by
  letI := hK
  let G := F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
  let T := G.totalRightDerived DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))
  let α := G.totalRightDerivedUnit DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))
  let I := (CochainComplex.kInjectiveResolutionFunctor C).obj K
  let q := (CochainComplex.kInjectiveResolutionInclusion C).app K
  letI : QuasiIso q := by
    dsimp only [q]
    infer_instance
  let e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj I :=
    asIso (DerivedCategory.Q.map q)
  letI : (DerivedCategory.Q.obj I).IsLE b :=
    DerivedCategory.TStructure.t.isLE_of_iso e b
  letI (n : ℤ) : Injective (I.X n) := by
    dsimp only [I]
    infer_instance
  letI : I.IsKInjective := by
    dsimp only [I]
    infer_instance
  letI : (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj I)).IsLE
      (b + (d : ℤ)) :=
    F.isLE_Q_mapHomologicalComplex_of_injective d hF I b inferInstance
  let u := (F.cochainUnitOfHomotopy T α).app I
  letI : IsIso u := F.isIso_cochainUnitOfHomotopy_totalRightDerived_of_isKInjective I
  let eI : DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj I) ≅
      T.obj (DerivedCategory.Q.obj I) := asIso u
  exact DerivedCategory.TStructure.t.isLE_of_iso
    (eI ≪≫ (T.mapIso e).symm) (b + (d : ℤ))

/-- A uniform ordinary upper bound gives upper amplitude for the native
homotopy total right derived functor on every unbounded derived object. -/
theorem isLE_totalRightDerived_homotopy_of_isGrothendieckAbelian
    (d : ℕ) (hF : FunctorFamily.VanishesAbove F.rightDerived d)
    (K : DerivedCategory C) (b : ℤ) (hK : K.IsLE b) :
    (((F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
      DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))).obj K).IsLE
        (b + (d : ℤ)) := by
  letI := hK
  let Q : CochainComplex C ℤ ⥤ DerivedCategory C := DerivedCategory.Q
  let T := (F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))
  let e := Q.objObjPreimageIso K
  letI : (Q.obj (Q.objPreimage K)).IsLE b :=
    DerivedCategory.TStructure.t.isLE_of_iso e.symm b
  letI : (T.obj (Q.obj (Q.objPreimage K))).IsLE (b + (d : ℤ)) :=
    isLE_totalRightDerived_homotopy_Q_obj_of_vanishesAbove F d hF
      (Q.objPreimage K) b inferInstance
  exact DerivedCategory.TStructure.t.isLE_of_iso (T.mapIso e) (b + (d : ℤ))





/-- A uniform ordinary bound d≤3 kills H³ and H⁴ of the actual total right
 derived functor on τ≤−1(X[2]), for any unbounded derived object X. -/
theorem isZero_homology_three_and_four_totalRightDerived_truncLE_shift_two
    (d : ℕ) (hF : FunctorFamily.VanishesAbove F.rightDerived d)
    (X : DerivedCategory C) (hd : d ≤ 3) :
    IsZero ((DerivedCategory.homologyFunctor D 3).obj
      (((CategoryTheory.Functor.totalRightDerived (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up
        ℤ)))).obj ((DerivedCategory.TStructure.t.truncLE (-1)).obj (X⟦(2 : ℤ)⟧)))) ∧
    IsZero ((DerivedCategory.homologyFunctor D 4).obj
      (((CategoryTheory.Functor.totalRightDerived (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up
        ℤ)))).obj ((DerivedCategory.TStructure.t.truncLE (-1)).obj (X⟦(2 : ℤ)⟧)))) := by
  let K := (DerivedCategory.TStructure.t.truncLE (-1)).obj (X⟦(2 : ℤ)⟧)
  have hK : K.IsLE (-1) := inferInstance
  letI : (((CategoryTheory.Functor.totalRightDerived (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh) DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)))).obj
    K).IsLE (-1 + (d : ℤ)) :=
    F.isLE_totalRightDerived_homotopy_of_isGrothendieckAbelian d hF K (-1) hK
  exact ⟨DerivedCategory.isZero_of_isLE (((CategoryTheory.Functor.totalRightDerived
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) DerivedCategory.Qh
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)))).obj K) (-1 + (d : ℤ)) 3 (by omega),
    DerivedCategory.isZero_of_isLE (((CategoryTheory.Functor.totalRightDerived
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) DerivedCategory.Qh
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)))).obj K) (-1 + (d : ℤ)) 4 (by omega)⟩

/-- A uniform ordinary bound d≤4 kills H⁴ of the actual total right-derived
functor on τ≤−1(X[2]); degree three can be the upper endpoint. -/
theorem isZero_homology_four_totalRightDerived_truncLE_shift_two
    (d : ℕ) (hF : FunctorFamily.VanishesAbove F.rightDerived d)
    (X : DerivedCategory C) (hd : d ≤ 4) :
    IsZero ((DerivedCategory.homologyFunctor D 4).obj
      (((CategoryTheory.Functor.totalRightDerived (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up
        ℤ)))).obj ((DerivedCategory.TStructure.t.truncLE (-1)).obj (X⟦(2 : ℤ)⟧)))) := by
  let K := (DerivedCategory.TStructure.t.truncLE (-1)).obj (X⟦(2 : ℤ)⟧)
  have hK : K.IsLE (-1) := inferInstance
  letI : (((CategoryTheory.Functor.totalRightDerived (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh) DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)))).obj
    K).IsLE (-1 + (d : ℤ)) :=
    F.isLE_totalRightDerived_homotopy_of_isGrothendieckAbelian d hF K (-1) hK
  exact DerivedCategory.isZero_of_isLE (((CategoryTheory.Functor.totalRightDerived
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) DerivedCategory.Qh
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)))).obj K) (-1 + (d : ℤ)) 4 (by omega)

end CategoryTheory.Functor
