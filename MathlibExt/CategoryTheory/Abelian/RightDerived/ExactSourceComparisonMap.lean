/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.PrecompositionNormalization
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Canonical right-derived comparison maps for exact source functors

An exact source functor and left-exact additive coefficients define a
canonical comparison map by the outgoing universal property of the source
right-derived delta-functor. An arbitrary coefficient transformation into
the composite specifies its degree-zero normalization. Preservation of
injective objects is required only for identification with the earlier
precomposition isomorphism.

Specified cochain readers compose with these same comparison maps. Their
cochain and ordinary derived degrees are independent, and their cochain
and object naturality squares retain the original readers.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uA vA uB vB uD vD uI

namespace CategoryTheory.Functor.RightDerived

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasInjectiveResolutions A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasInjectiveResolutions B]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : A ⥤ B) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  (P : A ⥤ D) [P.Additive] [PreservesFiniteLimits P]
  (F : B ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  (α : P ⟶ S ⋙ F)

/-- Extend the original coefficient map into the exact source composite at every degree. -/
def exactSourceDeltaMap : P.rightDerivedDeltaFunctor ⟶
    CohomologicalDeltaFunctor.precompose S (precompShortExact S) F.rightDerivedDeltaFunctor :=
  CohomologicalDeltaFunctor.normalizedExtension P.rightDerivedDeltaFunctor
    (CohomologicalDeltaFunctor.precompose S (precompShortExact S) F.rightDerivedDeltaFunctor)
    P.isUniversal_rightDerivedDeltaFunctor P.rightDerivedZeroIsoSelf
    (precompTargetZeroIso S F) α

/-- Each degree is a canonical comparison map, without an invertibility assumption. -/
def rightDerivedExactSourceMap (n : ℕ) : P.rightDerived n ⟶ S ⋙ F.rightDerived n :=
  CohomologicalDeltaFunctor.Hom.app (exactSourceDeltaMap S P F α) n

/-- The degree-zero comparison retains the original coefficient transformation. -/
@[reassoc]
theorem rightDerivedExactSourceMap_zero_normalization :
    rightDerivedExactSourceMap S P F α 0 ≫ (precompTargetZeroIso S F).hom =
      P.rightDerivedZeroIsoSelf.hom ≫ α :=
  CohomologicalDeltaFunctor.normalizedExtension_normalization P.rightDerivedDeltaFunctor
    (CohomologicalDeltaFunctor.precompose S (precompShortExact S) F.rightDerivedDeltaFunctor)
    P.isUniversal_rightDerivedDeltaFunctor P.rightDerivedZeroIsoSelf
    (precompTargetZeroIso S F) α

/-- The actual native degree-zero units commute with the source comparison map. -/
@[reassoc]
theorem rightDerivedExactSourceMap_toRightDerivedZero_app (X : A) :
    α.app X ≫ F.toRightDerivedZero.app (S.obj X) =
      P.toRightDerivedZero.app X ≫ (rightDerivedExactSourceMap S P F α 0).app X := by
  have h := congrArg (fun η => η.app X)
    (rightDerivedExactSourceMap_zero_normalization S P F α)
  change (rightDerivedExactSourceMap S P F α 0).app X ≫
      F.rightDerivedZeroIsoSelf.hom.app (S.obj X) =
    P.rightDerivedZeroIsoSelf.hom.app X ≫ α.app X at h
  apply (cancel_mono (F.rightDerivedZeroIsoSelf.hom.app (S.obj X))).mp
  calc
    (α.app X ≫ F.toRightDerivedZero.app (S.obj X)) ≫
        F.rightDerivedZeroIsoSelf.hom.app (S.obj X) = α.app X := by
      change (α.app X ≫ F.rightDerivedZeroIsoSelf.inv.app (S.obj X)) ≫
        F.rightDerivedZeroIsoSelf.hom.app (S.obj X) = α.app X
      simp only [Category.assoc, Iso.inv_hom_id_app]
      simpa only using! Category.comp_id (α.app X)
    _ = (P.toRightDerivedZero.app X ≫
        (rightDerivedExactSourceMap S P F α 0).app X) ≫
        F.rightDerivedZeroIsoSelf.hom.app (S.obj X) := by
      rw [Category.assoc, h]
      change α.app X = P.rightDerivedZeroIsoSelf.inv.app X ≫
        (P.rightDerivedZeroIsoSelf.hom.app X ≫ α.app X)
      simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-- The normalized degree-zero map determines the entire source comparison morphism. -/
theorem exactSourceDeltaMap_unique
    (f : P.rightDerivedDeltaFunctor ⟶ CohomologicalDeltaFunctor.precompose S
      (precompShortExact S) F.rightDerivedDeltaFunctor)
    (h₀ : CohomologicalDeltaFunctor.Hom.app f 0 ≫ (precompTargetZeroIso S F).hom =
      P.rightDerivedZeroIsoSelf.hom ≫ α) : f = exactSourceDeltaMap S P F α := by
  apply CohomologicalDeltaFunctor.hom_eq_of_app_zero P.rightDerivedDeltaFunctor
    P.isUniversal_rightDerivedDeltaFunctor _
  apply (cancel_mono (precompTargetZeroIso S F).hom).mp
  exact h₀.trans (rightDerivedExactSourceMap_zero_normalization S P F α).symm

/-- Injective preservation recovers the existing precomposition isomorphism morphism. -/
theorem exactSourceDeltaMap_eq_precompDeltaIsoOfIso [S.PreservesInjectiveObjects]
    (e : P ≅ S ⋙ F) :
    exactSourceDeltaMap S P F e.hom = (precompDeltaIsoOfIso S F e).hom :=
  (precompDeltaIsoOfIso_normalizedExtension S F e).symm

section Readers

variable {I : Type uI} (c : ComplexShape I) (i : I)
  (K : HomologicalComplex A c) (n : ℕ) (X : A)
  (r : ((P.mapHomologicalComplex c).obj K).homology i ⟶ (P.rightDerived n).obj X)

/-- Compose the specified original cochain reader with the canonical source comparison. -/
def cochainReaderExactSourceTransport :
    ((P.mapHomologicalComplex c).obj K).homology i ⟶ (F.rightDerived n).obj (S.obj X) :=
  r ≫ (rightDerivedExactSourceMap S P F α n).app X

/-- Degree-zero readers retain their original coefficient and native unit maps. -/
@[reassoc]
theorem cochainReaderExactSourceTransport_unit
    (r₀ : ((P.mapHomologicalComplex c).obj K).homology i ⟶ P.obj X) :
    cochainReaderExactSourceTransport S P F α c i K 0 X
        (r₀ ≫ P.toRightDerivedZero.app X) =
      r₀ ≫ α.app X ≫ F.toRightDerivedZero.app (S.obj X) := by
  rw [cochainReaderExactSourceTransport, Category.assoc,
    ← rightDerivedExactSourceMap_toRightDerivedZero_app]

/-- Cochain and object maps preserve the supplied reader square through exact source change. -/
@[reassoc]
theorem cochainReaderExactSourceTransport_naturality
    {L : HomologicalComplex A c} {Y : A} (f : K ⟶ L) (g : X ⟶ Y)
    (s : ((P.mapHomologicalComplex c).obj L).homology i ⟶ (P.rightDerived n).obj Y)
    (h : HomologicalComplex.homologyMap ((P.mapHomologicalComplex c).map f) i ≫ s =
      r ≫ (P.rightDerived n).map g) :
    HomologicalComplex.homologyMap ((P.mapHomologicalComplex c).map f) i ≫
        cochainReaderExactSourceTransport S P F α c i L n Y s =
      cochainReaderExactSourceTransport S P F α c i K n X r ≫
        (F.rightDerived n).map (S.map g) := by
  exact (CommSq.mk h).vert_comp
    (CommSq.mk ((rightDerivedExactSourceMap S P F α n).naturality g)) |>.w

end Readers

end CategoryTheory.Functor.RightDerived
