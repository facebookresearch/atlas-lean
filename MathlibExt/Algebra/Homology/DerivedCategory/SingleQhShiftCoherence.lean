/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.CategoryTheory.Shift.SingleFunctorsLift
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Shift coherence of the original singleton localization chart

The comparison from a derived singleton to the localized bounded-homotopy
singleton is the native fully faithful preimage of
`DerivedCategory.singleFunctorIsoCompQh`. These are the actual comparisons
used by the retained right-derived singleton-unit target chart.

Their shift square is obtained from the native morphism of singleton
families, using the two native full-subcategory lifts. No singleton chart
or shift compatibility is supplied as an input.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe u v w

namespace DerivedCategory.Plus

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The original singleton localization comparisons respect every actual
singleton shift. This identifies the bounded target chart with the raw
homotopy-family shift chart. -/
theorem singleQhComparison_shift (m a b : ℤ) (hab : m + a = b) (X : C) :
    let q : ∀ n : ℤ, singleFunctor C n ≅
        HomotopyCategory.Plus.singleFunctor C n ⋙ Qh :=
      fun n => Functor.fullyFaithfulCancelRight ι
        (DerivedCategory.singleFunctorIsoCompQh C n)
    ((singleFunctors C).shiftIso m a b hab).hom.app X ≫ (q a).hom.app X =
      ((q b).hom.app X)⟦m⟧' ≫
        (((HomotopyCategory.Plus.singleFunctors C).postcomp Qh).shiftIso
          m a b hab).hom.app X := by
  dsimp only
  let L : Plus C ⥤ DerivedCategory C := ι
  let S := singleFunctors C
  let T := (HomotopyCategory.Plus.singleFunctors C).postcomp Qh
  let q : ∀ n : ℤ, singleFunctor C n ≅
      HomotopyCategory.Plus.singleFunctor C n ⋙ Qh :=
    fun n => Functor.fullyFaithfulCancelRight L
      (DerivedCategory.singleFunctorIsoCompQh C n)
  let eD : S.postcomp L ≅ DerivedCategory.singleFunctors C := by
    dsimp only [S, L, singleFunctors]
    exact SingleFunctors.liftPostcompIso ..
  let eH : (HomotopyCategory.Plus.singleFunctors C).postcomp
      (HomotopyCategory.Plus.ι C) ≅ HomotopyCategory.singleFunctors C := by
    dsimp only [HomotopyCategory.Plus.singleFunctors]
    exact SingleFunctors.liftPostcompIso ..
  let eV : S.postcomp L ≅ T.postcomp L :=
    eD ≪≫ DerivedCategory.singleFunctorsPostcompQhIso C ≪≫
      (SingleFunctors.postcompFunctor C ℤ (DerivedCategory.Qh :
        HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C)).mapIso eH.symm ≪≫
      SingleFunctors.postcompPostcompIso (HomotopyCategory.Plus.singleFunctors C)
        (HomotopyCategory.Plus.ι C) DerivedCategory.Qh ≪≫
      SingleFunctors.postcompIsoOfIso (HomotopyCategory.Plus.singleFunctors C)
        (QhCompιIsoιCompQh C).symm ≪≫
      (SingleFunctors.postcompPostcompIso (HomotopyCategory.Plus.singleFunctors C)
        Qh L).symm
  have hV (n : ℤ) (Y : C) : (eV.hom.hom n).app Y =
      (DerivedCategory.singleFunctorIsoCompQh C n).hom.app Y := by
    simp [eV, eD, eH, S, T, L, SingleFunctors.liftPostcompIso,
      SingleFunctors.postcompFunctor, SingleFunctors.postcompPostcompIso,
      SingleFunctors.postcompIsoOfIso, SingleFunctors.isoMk, Functor.mapIso,
      DerivedCategory.singleFunctorIsoCompQh, SingleFunctors.evaluation,
      QhCompιIsoιCompQh]
  have hq (n : ℤ) (Y : C) : L.map ((q n).hom.app Y) = (eV.hom.hom n).app Y := by
    rw [hV]
    simp only [q, Functor.fullyFaithfulCancelRight_hom_app, Functor.map_preimage]
  change (S.shiftIso m a b hab).hom.app X ≫ (q a).hom.app X =
    ((q b).hom.app X)⟦m⟧' ≫ (T.shiftIso m a b hab).hom.app X
  apply L.map_injective
  apply (cancel_epi ((L.commShiftIso m).inv.app ((S.functor b).obj X))).1
  simp only [Functor.map_comp, Category.assoc]
  have hn := (L.commShiftIso m).inv.naturality ((q b).hom.app X)
  dsimp only [Functor.comp_map] at hn
  rw [← reassoc_of% hn]
  have hc := congr_app (eV.hom.comm m a b hab) X
  simpa only [SingleFunctors.postcomp_shiftIso_hom_app, whiskerRight_app,
    Category.assoc, ← hq] using hc

end DerivedCategory.Plus
