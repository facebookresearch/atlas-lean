/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactSourceCoefficientNaturality
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactPostcompositionCoherence
public import MathlibExt.CategoryTheory.Abelian.RightDerived.CochainReaderTargetTransport

/-!
# Exact target transport of canonical source-comparison maps

The normalized comparison for an exact source change commutes with exact
target transport. The two target comparison isomorphisms retain the same
source-comparison map in every degree. Specified cochain readers satisfy
the corresponding interchange law, independently of their cochain degree.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uA vA uB vB uD vD uE vE uM vM uI

namespace CategoryTheory.Functor.RightDerived

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasInjectiveResolutions A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasInjectiveResolutions B]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]

private theorem zero_target_comparison_hom
    {M : Type uM} [Category.{vM} M] [Abelian M] [HasInjectiveResolutions M]
    (Q : M ⥤ D) [Q.Additive] [PreservesFiniteLimits Q]
    (U : D ⥤ E) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (X : M) :
    (Q.rightDerivedCompIso U 0).hom.app X ≫ U.map (Q.rightDerivedZeroIsoSelf.hom.app X) =
      (Q ⋙ U).rightDerivedZeroIsoSelf.hom.app X := by
  apply (cancel_epi ((Q ⋙ U).toRightDerivedZero.app X)).mp
  rw [← Category.assoc, toRightDerivedZero_comp_rightDerivedCompIso_hom_app, ← U.map_comp]
  change U.map (Q.rightDerivedZeroIsoSelf.inv.app X ≫
      Q.rightDerivedZeroIsoSelf.hom.app X) =
    (Q ⋙ U).rightDerivedZeroIsoSelf.inv.app X ≫
      (Q ⋙ U).rightDerivedZeroIsoSelf.hom.app X
  simp only [NatIso.inv_hom_id_app, Functor.map_id]

private theorem zero_target_comparison_inv
    {M : Type uM} [Category.{vM} M] [Abelian M] [HasInjectiveResolutions M]
    (Q : M ⥤ D) [Q.Additive] [PreservesFiniteLimits Q]
    (U : D ⥤ E) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (X : M) :
    (Q.rightDerivedCompIso U 0).inv.app X ≫
        (Q ⋙ U).rightDerivedZeroIsoSelf.hom.app X =
      U.map (Q.rightDerivedZeroIsoSelf.hom.app X) := by
  apply (cancel_epi ((Q.rightDerivedCompIso U 0).hom.app X)).mp
  calc
    _ = (Q ⋙ U).rightDerivedZeroIsoSelf.hom.app X := by
      simp only [← Category.assoc, NatIso.hom_inv_id_app, Category.id_comp]
    _ = _ := (zero_target_comparison_hom Q U X).symm

variable (S : A ⥤ B) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  (P : A ⥤ D) [P.Additive] [PreservesFiniteLimits P]
  (F : B ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  (α : P ⟶ S ⋙ F)
  (U : D ⥤ E) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]

private def exactSourceTargetRoute : (P ⋙ U).rightDerivedDeltaFunctor ⟶
    CohomologicalDeltaFunctor.precompose S (precompShortExact S)
      (F ⋙ U).rightDerivedDeltaFunctor :=
  CohomologicalDeltaFunctor.homMk A E
    (fun n => (P.rightDerivedCompIso U n).hom ≫
      whiskerRight (rightDerivedExactSourceMap S P F α n) U ≫
      whiskerLeft S (F.rightDerivedCompIso U n).inv)
    (fun n Z => by
      let ZS : ShortComplex.ShortExactSequences B :=
        ⟨Z.obj.map S, precompShortExact S Z.obj Z.property⟩
      have h₁ := (rightDerivedCompIso_hom_connecting_app P U n Z).symm
      have hS := DeltaFunctor.System.comm (exactSourceDeltaMap S P F α).hom n Z
      change (rightDerivedConnecting P n).app Z ≫
          (rightDerivedExactSourceMap S P F α (n + 1)).app Z.obj.X₁ =
        (rightDerivedExactSourceMap S P F α n).app Z.obj.X₃ ≫
          (rightDerivedConnecting F n).app ZS at hS
      have h₂ : U.map ((rightDerivedConnecting P n).app Z) ≫
          U.map ((rightDerivedExactSourceMap S P F α (n + 1)).app Z.obj.X₁) =
        U.map ((rightDerivedExactSourceMap S P F α n).app Z.obj.X₃) ≫
          U.map ((rightDerivedConnecting F n).app ZS) := by
        simpa only [Functor.map_comp] using U.congr_map hS
      have h₃ := (rightDerivedCompIso_inv_connecting_app F U n ZS).symm
      change (rightDerivedConnecting (P ⋙ U) n).app Z ≫
          ((P.rightDerivedCompIso U (n + 1)).hom.app Z.obj.X₁ ≫
            U.map ((rightDerivedExactSourceMap S P F α (n + 1)).app Z.obj.X₁) ≫
            (F.rightDerivedCompIso U (n + 1)).inv.app (S.obj Z.obj.X₁)) =
        ((P.rightDerivedCompIso U n).hom.app Z.obj.X₃ ≫
          U.map ((rightDerivedExactSourceMap S P F α n).app Z.obj.X₃) ≫
          (F.rightDerivedCompIso U n).inv.app (S.obj Z.obj.X₃)) ≫
            (rightDerivedConnecting (F ⋙ U) n).app ZS
      exact (CommSq.mk h₁).vert_comp ((CommSq.mk h₂).vert_comp (CommSq.mk h₃)) |>.w)

private theorem exactSourceTargetRoute_eq :
    exactSourceTargetRoute S P F α U =
      exactSourceDeltaMap S (P ⋙ U) (F ⋙ U) (whiskerRight α U) := by
  apply exactSourceDeltaMap_unique S (P ⋙ U) (F ⋙ U) (whiskerRight α U)
  apply NatTrans.ext
  funext X
  have hα := congrArg (fun η => η.app X)
    (rightDerivedExactSourceMap_zero_normalization S P F α)
  change (rightDerivedExactSourceMap S P F α 0).app X ≫
      F.rightDerivedZeroIsoSelf.hom.app (S.obj X) =
    P.rightDerivedZeroIsoSelf.hom.app X ≫ α.app X at hα
  change ((P.rightDerivedCompIso U 0).hom.app X ≫
      U.map ((rightDerivedExactSourceMap S P F α 0).app X) ≫
      (F.rightDerivedCompIso U 0).inv.app (S.obj X)) ≫
      (F ⋙ U).rightDerivedZeroIsoSelf.hom.app (S.obj X) =
    (P ⋙ U).rightDerivedZeroIsoSelf.hom.app X ≫ U.map (α.app X)
  calc
    _ = (P.rightDerivedCompIso U 0).hom.app X ≫
        U.map ((rightDerivedExactSourceMap S P F α 0).app X) ≫
        ((F.rightDerivedCompIso U 0).inv.app (S.obj X) ≫
          (F ⋙ U).rightDerivedZeroIsoSelf.hom.app (S.obj X)) := by
      rw [Category.assoc, Category.assoc]
    _ = (P.rightDerivedCompIso U 0).hom.app X ≫
        U.map ((rightDerivedExactSourceMap S P F α 0).app X) ≫
        U.map (F.rightDerivedZeroIsoSelf.hom.app (S.obj X)) := by
      rw [zero_target_comparison_inv]
    _ = (P.rightDerivedCompIso U 0).hom.app X ≫
        U.map ((rightDerivedExactSourceMap S P F α 0).app X ≫
          F.rightDerivedZeroIsoSelf.hom.app (S.obj X)) := by rw [Functor.map_comp]
    _ = (P.rightDerivedCompIso U 0).hom.app X ≫
        U.map (P.rightDerivedZeroIsoSelf.hom.app X ≫ α.app X) := by rw [hα]
    _ = ((P.rightDerivedCompIso U 0).hom.app X ≫
        U.map (P.rightDerivedZeroIsoSelf.hom.app X)) ≫ U.map (α.app X) := by
      rw [Functor.map_comp, Category.assoc]
    _ = _ := by rw [zero_target_comparison_hom]

/-- Exact target transport retains the same canonical source-comparison map. -/
@[reassoc]
theorem rightDerivedExactSourceMap_target_transport (n : ℕ) :
    rightDerivedExactSourceMap S (P ⋙ U) (F ⋙ U) (whiskerRight α U) n ≫
        whiskerLeft S (F.rightDerivedCompIso U n).hom =
      (P.rightDerivedCompIso U n).hom ≫
        whiskerRight (rightDerivedExactSourceMap S P F α n) U := by
  apply NatTrans.ext
  funext X
  have h := congrArg (fun f => (CohomologicalDeltaFunctor.Hom.app f n).app X)
    (exactSourceTargetRoute_eq S P F α U).symm
  change (rightDerivedExactSourceMap S (P ⋙ U) (F ⋙ U) (whiskerRight α U) n).app X =
    (P.rightDerivedCompIso U n).hom.app X ≫
      U.map ((rightDerivedExactSourceMap S P F α n).app X) ≫
      (F.rightDerivedCompIso U n).inv.app (S.obj X) at h
  rw [h]
  simp only [Category.assoc, NatIso.inv_hom_id_app, Category.comp_id]

/-- The two source/target orders retain the specified original cochain reader. -/
@[reassoc]
theorem cochainReaderExactSourceTransport_target_interchange
    {I : Type uI} (c : ComplexShape I) (i : I) (K : HomologicalComplex A c)
    (n : ℕ) (X : A)
    (r : ((P.mapHomologicalComplex c).obj K).homology i ⟶ (P.rightDerived n).obj X) :
    cochainDerivedReaderTargetTransport c i P U K n X r ≫
        (rightDerivedExactSourceMap S (P ⋙ U) (F ⋙ U) (whiskerRight α U) n).app X =
      ((HomologicalComplex.mapHomologyFunctorIso (c := c) i U).app
          ((P.mapHomologicalComplex c).obj K)).hom ≫
        U.map (cochainReaderExactSourceTransport S P F α c i K n X r) ≫
        (F.rightDerivedCompIso U n).inv.app (S.obj X) := by
  have h := congrArg (fun η => η.app X)
    (rightDerivedExactSourceMap_target_transport S P F α U n)
  change (rightDerivedExactSourceMap S (P ⋙ U) (F ⋙ U) (whiskerRight α U) n).app X ≫
      (F.rightDerivedCompIso U n).hom.app (S.obj X) =
    (P.rightDerivedCompIso U n).hom.app X ≫
      U.map ((rightDerivedExactSourceMap S P F α n).app X) at h
  apply (cancel_mono ((F.rightDerivedCompIso U n).hom.app (S.obj X))).mp
  calc
    _ = cochainDerivedReaderTargetTransport c i P U K n X r ≫
        ((rightDerivedExactSourceMap S (P ⋙ U) (F ⋙ U) (whiskerRight α U) n).app X ≫
          (F.rightDerivedCompIso U n).hom.app (S.obj X)) := Category.assoc _ _ _
    _ = cochainDerivedReaderTargetTransport c i P U K n X r ≫
        ((P.rightDerivedCompIso U n).hom.app X ≫
          U.map ((rightDerivedExactSourceMap S P F α n).app X)) := by rw [h]
    _ = (cochainDerivedReaderTargetTransport c i P U K n X r ≫
        (P.rightDerivedCompIso U n).hom.app X) ≫
          U.map ((rightDerivedExactSourceMap S P F α n).app X) := (Category.assoc _ _ _).symm
    _ = (((HomologicalComplex.mapHomologyFunctorIso (c := c) i U).app
        ((P.mapHomologicalComplex c).obj K)).hom ≫ U.map r) ≫
          U.map ((rightDerivedExactSourceMap S P F α n).app X) := by
      rw [cochainDerivedReaderTargetTransport_comparison]
    _ = ((HomologicalComplex.mapHomologyFunctorIso (c := c) i U).app
        ((P.mapHomologicalComplex c).obj K)).hom ≫
          U.map (r ≫ (rightDerivedExactSourceMap S P F α n).app X) := by
      rw [Functor.map_comp, Category.assoc]
    _ = _ := by
      simp only [cochainReaderExactSourceTransport, Category.assoc,
        NatIso.inv_hom_id_app, Category.comp_id]

end CategoryTheory.Functor.RightDerived
