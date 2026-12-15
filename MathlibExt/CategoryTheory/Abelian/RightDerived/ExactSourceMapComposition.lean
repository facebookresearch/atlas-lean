/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactSourceMapAdditivity
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactSourceTargetTransport

/-!
# Composition of canonical exact-source comparison maps

Two exact source functors and two original coefficient transformations give
the same comparison by successive universal extension or by extension along
the composite source functor. Native associators retain the grouping of both
the original coefficient map and every derived degree. The corresponding
cochain readers have the same composition law, independently of their degree.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uA vA uB vB uC vC uD vD uI

namespace CategoryTheory.Functor.RightDerived

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasInjectiveResolutions A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasInjectiveResolutions B]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : A ⥤ B) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  (T : B ⥤ C) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  (P : A ⥤ D) [P.Additive] [PreservesFiniteLimits P]
  (Q : B ⥤ D) [Q.Additive] [PreservesFiniteLimits Q]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  (α : P ⟶ S ⋙ Q) (β : Q ⟶ T ⋙ F)

private def compositeSourceRoute : P.rightDerivedDeltaFunctor ⟶
    CohomologicalDeltaFunctor.precompose (S ⋙ T) (precompShortExact (S ⋙ T))
      F.rightDerivedDeltaFunctor :=
  CohomologicalDeltaFunctor.homMk A D
    (fun n => rightDerivedExactSourceMap S P Q α n ≫
      whiskerLeft S (rightDerivedExactSourceMap T Q F β n) ≫
      (Functor.associator S T (F.rightDerived n)).inv)
    (fun n Z => by
      let ZS : ShortComplex.ShortExactSequences B :=
        ⟨Z.obj.map S, precompShortExact S Z.obj Z.property⟩
      let ZST : ShortComplex.ShortExactSequences C :=
        ⟨Z.obj.map (S ⋙ T), precompShortExact (S ⋙ T) Z.obj Z.property⟩
      have hS := DeltaFunctor.System.comm (exactSourceDeltaMap S P Q α).hom n Z
      have hT := DeltaFunctor.System.comm (exactSourceDeltaMap T Q F β).hom n ZS
      change (P.rightDerivedDeltaFunctor.connecting n).app Z ≫
          (rightDerivedExactSourceMap S P Q α (n + 1)).app Z.obj.X₁ =
        (rightDerivedExactSourceMap S P Q α n).app Z.obj.X₃ ≫
          (Q.rightDerivedDeltaFunctor.connecting n).app ZS at hS
      change (Q.rightDerivedDeltaFunctor.connecting n).app ZS ≫
          (rightDerivedExactSourceMap T Q F β (n + 1)).app (S.obj Z.obj.X₁) =
        (rightDerivedExactSourceMap T Q F β n).app (S.obj Z.obj.X₃) ≫
          (F.rightDerivedDeltaFunctor.connecting n).app ZST at hT
      simpa only [Functor.associator_inv_app, Category.comp_id] using
        ((CommSq.mk hS).vert_comp (CommSq.mk hT)).w)

private theorem compositeSourceRoute_eq :
    compositeSourceRoute S T P Q F α β =
      exactSourceDeltaMap (S ⋙ T) P F
        (α ≫ whiskerLeft S β ≫ (Functor.associator S T F).inv) := by
  apply exactSourceDeltaMap_unique (S ⋙ T) P F
    (α ≫ whiskerLeft S β ≫ (Functor.associator S T F).inv)
  apply NatTrans.ext
  funext X
  have hS := congrArg (fun η => η.app X)
    (rightDerivedExactSourceMap_zero_normalization S P Q α)
  have hT := congrArg (fun η => η.app (S.obj X))
    (rightDerivedExactSourceMap_zero_normalization T Q F β)
  change (rightDerivedExactSourceMap S P Q α 0).app X ≫
      Q.rightDerivedZeroIsoSelf.hom.app (S.obj X) =
    P.rightDerivedZeroIsoSelf.hom.app X ≫ α.app X at hS
  change (rightDerivedExactSourceMap T Q F β 0).app (S.obj X) ≫
      F.rightDerivedZeroIsoSelf.hom.app (T.obj (S.obj X)) =
    Q.rightDerivedZeroIsoSelf.hom.app (S.obj X) ≫ β.app (S.obj X) at hT
  change ((rightDerivedExactSourceMap S P Q α 0).app X ≫
      (rightDerivedExactSourceMap T Q F β 0).app (S.obj X) ≫
      (Functor.associator S T (F.rightDerived 0)).inv.app X) ≫
      F.rightDerivedZeroIsoSelf.hom.app (T.obj (S.obj X)) =
    P.rightDerivedZeroIsoSelf.hom.app X ≫ (α.app X ≫ β.app (S.obj X) ≫
      (Functor.associator S T F).inv.app X)
  simp only [Functor.associator_inv_app, Category.comp_id]
  calc
    _ = (rightDerivedExactSourceMap S P Q α 0).app X ≫
        ((rightDerivedExactSourceMap T Q F β 0).app (S.obj X) ≫
          F.rightDerivedZeroIsoSelf.hom.app (T.obj (S.obj X))) := Category.assoc _ _ _
    _ = (rightDerivedExactSourceMap S P Q α 0).app X ≫
        (Q.rightDerivedZeroIsoSelf.hom.app (S.obj X) ≫ β.app (S.obj X)) := by rw [hT]
    _ = ((rightDerivedExactSourceMap S P Q α 0).app X ≫
        Q.rightDerivedZeroIsoSelf.hom.app (S.obj X)) ≫ β.app (S.obj X) :=
      (Category.assoc _ _ _).symm
    _ = (P.rightDerivedZeroIsoSelf.hom.app X ≫ α.app X) ≫ β.app (S.obj X) := by rw [hS]
    _ = _ := Category.assoc _ _ _

/-- Two outgoing comparison maps compose to the original normalized composite-source map. -/
@[reassoc]
theorem rightDerivedExactSourceMap_comp (n : ℕ) :
    rightDerivedExactSourceMap S P Q α n ≫
        whiskerLeft S (rightDerivedExactSourceMap T Q F β n) ≫
        (Functor.associator S T (F.rightDerived n)).inv =
      rightDerivedExactSourceMap (S ⋙ T) P F
        (α ≫ whiskerLeft S β ≫ (Functor.associator S T F).inv) n :=
  congrArg (fun f => CohomologicalDeltaFunctor.Hom.app f n)
    (compositeSourceRoute_eq S T P Q F α β)

/-- The same original cochain reader has the same two-source comparison path. -/
@[reassoc]
theorem cochainReaderExactSourceTransport_comp
    {I : Type uI} (c : ComplexShape I) (i : I) (K : HomologicalComplex A c)
    (n : ℕ) (X : A)
    (r : ((P.mapHomologicalComplex c).obj K).homology i ⟶ (P.rightDerived n).obj X) :
    cochainReaderExactSourceTransport S P Q α c i K n X r ≫
        (rightDerivedExactSourceMap T Q F β n).app (S.obj X) ≫
        (Functor.associator S T (F.rightDerived n)).inv.app X =
      cochainReaderExactSourceTransport (S ⋙ T) P F
        (α ≫ whiskerLeft S β ≫ (Functor.associator S T F).inv) c i K n X r := by
  have h := congrArg (fun η => η.app X) (rightDerivedExactSourceMap_comp S T P Q F α β n)
  simp only [cochainReaderExactSourceTransport]
  simpa only [Category.assoc] using congrArg (fun f => r ≫ f) h

/-- Two source changes retain their composition when transported by an exact target. -/
theorem rightDerivedExactSourceMap_comp_target_transport
    {E : Type*} [Category* E] [Abelian E]
    (U : D ⥤ E) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (n : ℕ) :
    (rightDerivedExactSourceMap S (P ⋙ U) (Q ⋙ U) (whiskerRight α U) n ≫
        whiskerLeft S (rightDerivedExactSourceMap T (Q ⋙ U) (F ⋙ U)
          (whiskerRight β U) n) ≫
        (Functor.associator S T ((F ⋙ U).rightDerived n)).inv) ≫
        whiskerLeft (S ⋙ T) (F.rightDerivedCompIso U n).hom =
      (P.rightDerivedCompIso U n).hom ≫
        whiskerRight (rightDerivedExactSourceMap S P Q α n ≫
          whiskerLeft S (rightDerivedExactSourceMap T Q F β n) ≫
          (Functor.associator S T (F.rightDerived n)).inv) U := by
  have hα : whiskerRight α U ≫ whiskerLeft S (whiskerRight β U) ≫
      (Functor.associator S T (F ⋙ U)).inv =
    whiskerRight (α ≫ whiskerLeft S β ≫ (Functor.associator S T F).inv) U := by
    apply NatTrans.ext
    funext X
    change U.map (α.app X) ≫ U.map (β.app (S.obj X)) ≫ 𝟙 _ =
      U.map (α.app X ≫ β.app (S.obj X) ≫ 𝟙 _)
    simp only [Category.comp_id, Functor.map_comp]
  have hL := rightDerivedExactSourceMap_comp S T (P ⋙ U) (Q ⋙ U) (F ⋙ U)
    (whiskerRight α U) (whiskerRight β U) n
  have hR := rightDerivedExactSourceMap_comp S T P Q F α β n
  rw [hL, hα, hR]
  exact rightDerivedExactSourceMap_target_transport (S ⋙ T) P F
    (α ≫ whiskerLeft S β ≫ (Functor.associator S T F).inv) U n

end CategoryTheory.Functor.RightDerived
