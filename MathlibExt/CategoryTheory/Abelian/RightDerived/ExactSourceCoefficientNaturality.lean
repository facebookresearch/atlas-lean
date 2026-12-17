/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactSourceComparisonMap

/-!
# Coefficient naturality of exact-source derived comparison maps

The normalized exact-source comparison commutes with arbitrary transformations
of the original source coefficient and of the coefficient functor after source
change. Both identities follow from its actual outgoing universal property and
the same original degree-zero coefficient maps.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uA vA uB vB uD vD

namespace CategoryTheory.Functor.RightDerived

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasInjectiveResolutions A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasInjectiveResolutions B]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : A ⥤ B) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  (P Q : A ⥤ D) [P.Additive] [Q.Additive]
  [PreservesFiniteLimits P] [PreservesFiniteLimits Q]
  (F : B ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- Source coefficient transformations commute with the same universal comparison map. -/
theorem exactSourceDeltaMap_source_naturality (β : P ⟶ Q) (α : Q ⟶ S ⋙ F) :
    NatTrans.rightDerivedDeltaFunctorMap β ≫ exactSourceDeltaMap S Q F α =
      exactSourceDeltaMap S P F (β ≫ α) := by
  apply exactSourceDeltaMap_unique S P F (β ≫ α)
  apply NatTrans.ext
  funext X
  have hα := congrArg (fun η => η.app X)
    (rightDerivedExactSourceMap_zero_normalization S Q F α)
  change (rightDerivedExactSourceMap S Q F α 0).app X ≫
      F.rightDerivedZeroIsoSelf.hom.app (S.obj X) =
    Q.rightDerivedZeroIsoSelf.hom.app X ≫ α.app X at hα
  have hβ := NatTrans.rightDerived_zeroIsoSelf β X
  change ((NatTrans.rightDerived β 0).app X ≫
      (rightDerivedExactSourceMap S Q F α 0).app X) ≫
      F.rightDerivedZeroIsoSelf.hom.app (S.obj X) =
    P.rightDerivedZeroIsoSelf.hom.app X ≫ (β.app X ≫ α.app X)
  calc
    _ = (NatTrans.rightDerived β 0).app X ≫
        ((rightDerivedExactSourceMap S Q F α 0).app X ≫
          F.rightDerivedZeroIsoSelf.hom.app (S.obj X)) := Category.assoc _ _ _
    _ = (NatTrans.rightDerived β 0).app X ≫
        (Q.rightDerivedZeroIsoSelf.hom.app X ≫ α.app X) := by rw [hα]
    _ = ((NatTrans.rightDerived β 0).app X ≫
        Q.rightDerivedZeroIsoSelf.hom.app X) ≫ α.app X := (Category.assoc _ _ _).symm
    _ = (P.rightDerivedZeroIsoSelf.hom.app X ≫ β.app X) ≫ α.app X := by rw [hβ]
    _ = _ := Category.assoc _ _ _

/-- The ordinary degree maps retain the same source coefficient transformation. -/
theorem rightDerivedExactSourceMap_source_naturality
    (β : P ⟶ Q) (α : Q ⟶ S ⋙ F) (n : ℕ) :
    NatTrans.rightDerived β n ≫ rightDerivedExactSourceMap S Q F α n =
      rightDerivedExactSourceMap S P F (β ≫ α) n :=
  congrArg (fun f => CohomologicalDeltaFunctor.Hom.app f n)
    (exactSourceDeltaMap_source_naturality S P Q F β α)

/-- Changing the coefficient after source change commutes with the original comparison. -/
theorem exactSourceDeltaMap_coefficient_naturality
    (G : B ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    (τ : F ⟶ G) (α : P ⟶ S ⋙ F) :
    exactSourceDeltaMap S P F α ≫
        (CohomologicalDeltaFunctor.precomposeFunctor S (precompShortExact S)).map
          (NatTrans.rightDerivedDeltaFunctorMap τ) =
      exactSourceDeltaMap S P G (α ≫ whiskerLeft S τ) := by
  apply exactSourceDeltaMap_unique S P G (α ≫ whiskerLeft S τ)
  apply NatTrans.ext
  funext X
  have hα := congrArg (fun η => η.app X)
    (rightDerivedExactSourceMap_zero_normalization S P F α)
  change (rightDerivedExactSourceMap S P F α 0).app X ≫
      F.rightDerivedZeroIsoSelf.hom.app (S.obj X) =
    P.rightDerivedZeroIsoSelf.hom.app X ≫ α.app X at hα
  have hτ := NatTrans.rightDerived_zeroIsoSelf τ (S.obj X)
  change ((rightDerivedExactSourceMap S P F α 0).app X ≫
      (NatTrans.rightDerived τ 0).app (S.obj X)) ≫
      G.rightDerivedZeroIsoSelf.hom.app (S.obj X) =
    P.rightDerivedZeroIsoSelf.hom.app X ≫ (α.app X ≫ τ.app (S.obj X))
  calc
    _ = (rightDerivedExactSourceMap S P F α 0).app X ≫
        ((NatTrans.rightDerived τ 0).app (S.obj X) ≫
          G.rightDerivedZeroIsoSelf.hom.app (S.obj X)) := Category.assoc _ _ _
    _ = (rightDerivedExactSourceMap S P F α 0).app X ≫
        (F.rightDerivedZeroIsoSelf.hom.app (S.obj X) ≫ τ.app (S.obj X)) := by rw [hτ]
    _ = ((rightDerivedExactSourceMap S P F α 0).app X ≫
        F.rightDerivedZeroIsoSelf.hom.app (S.obj X)) ≫ τ.app (S.obj X) :=
      (Category.assoc _ _ _).symm
    _ = (P.rightDerivedZeroIsoSelf.hom.app X ≫ α.app X) ≫ τ.app (S.obj X) := by rw [hα]
    _ = _ := Category.assoc _ _ _

/-- Every derived degree uses the same coefficient map after the exact source change. -/
theorem rightDerivedExactSourceMap_coefficient_naturality
    (G : B ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    (τ : F ⟶ G) (α : P ⟶ S ⋙ F) (n : ℕ) :
    rightDerivedExactSourceMap S P F α n ≫ whiskerLeft S (NatTrans.rightDerived τ n) =
      rightDerivedExactSourceMap S P G (α ≫ whiskerLeft S τ) n :=
  congrArg (fun f => CohomologicalDeltaFunctor.Hom.app f n)
    (exactSourceDeltaMap_coefficient_naturality S P F G τ α)

end CategoryTheory.Functor.RightDerived
