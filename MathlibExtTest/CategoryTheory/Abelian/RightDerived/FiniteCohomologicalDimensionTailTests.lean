/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.CategoryTheory.Abelian.RightDerived.FiniteCohomologicalDimensionTail
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.Tactic.NormNum

/-!
# A nonzero shifted truncation with no lower cohomological bound

A rational module occurs in every degree at most one, with zero
differentials. After the actual shift by two, its last nonzero cohomology
is in degree minus one. Canonical truncation at minus one retains the
entire negative cohomology tail. The actual functorial injective model
comes from the native equivalence with injective rational modules, and
the coefficient functor is the forgetful functor to abelian groups.
Its ordinary positive right-derived values vanish by native injectivity.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

namespace MathlibExtTest.FiniteCohomologicalDimensionTail

private abbrev C := ModuleCat.{0} ℚ
private abbrev D := AddCommGrpCat.{0}
private abbrev Q : C := ModuleCat.of ℚ ℚ
private abbrev F : C ⥤ D := forget₂ C D

private instance : HasDerivedCategory C := HasDerivedCategory.standard C
private instance : HasDerivedCategory D := HasDerivedCategory.standard D

private instance (X : C) : Injective X := by
  letI : Module.Injective ℚ X := Module.injective_of_isSemisimpleRing ℚ X
  exact Module.injective_object_of_injective_module ℚ X

private instance : (InjectiveObject.ι C).EssSurj where
  mem_essImage X := ⟨⟨X, inferInstance⟩, ⟨Iso.refl X⟩⟩

private instance : (InjectiveObject.ι C).IsEquivalence where

private abbrev E : InjectiveObject C ≌ C := (InjectiveObject.ι C).asEquivalence
private abbrev EC := E.mapHomologicalComplex (ComplexShape.up ℤ)
private abbrev B := (InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)
private abbrev ρ : CochainComplex C ℤ ⥤ CochainComplex (InjectiveObject C) ℤ := EC.inverse
private abbrev ι : 𝟭 (CochainComplex C ℤ) ⟶ ρ ⋙ B := EC.counitIso.inv

private lemma resolution_quasiIso (K : CochainComplex C ℤ) : QuasiIso (ι.app K) := by
  haveI : IsIso (ι.app K) := by dsimp only [ι]; infer_instance
  exact quasiIso_of_isIso _

private lemma finite_dimension : FunctorFamily.VanishesAbove F.rightDerived 0 := by
  intro p hp X
  cases p with
  | zero => omega
  | succ p => exact F.isZero_rightDerived_obj_injective_succ p X

private lemma finite_dimension_four : FunctorFamily.VanishesAbove F.rightDerived 4 := by
  intro p hp X
  exact finite_dimension p (by omega) X

private abbrev G := F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q
private abbrev W := HomologicalComplex.quasiIso C (ComplexShape.up ℤ)

private instance : G.HasRightDerivedFunctor W :=
  F.hasRightDerivedFunctor_of_functorialInjectiveResolutions 0 finite_dimension
    ρ ι resolution_quasiIso

private abbrev R : DerivedCategory C ⥤ DerivedCategory D :=
  G.totalRightDerived DerivedCategory.Q W
private abbrev ε : G ⟶ DerivedCategory.Q ⋙ R :=
  G.totalRightDerivedUnit DerivedCategory.Q W

private abbrev term (i : ℤ) : C := if i ≤ 1 then Q else 0
private abbrev A : CochainComplex C ℤ :=
  CochainComplex.of term (fun _ => 0) (by intro i; simp)
private abbrev DA : DerivedCategory C := DerivedCategory.Q.obj A
private abbrev S : DerivedCategory C := DA⟦(2 : ℤ)⟧
private abbrev Tail : DerivedCategory C :=
  (DerivedCategory.TStructure.t.truncLE (-1)).obj S

private instance : A.IsStrictlyLE 1 := by
  apply (CochainComplex.isStrictlyLE_iff A 1).mpr
  intro i hi
  have h : ¬ i ≤ 1 := by omega
  change IsZero (term i)
  simpa only [term, if_neg h] using (isZero_zero C)

private instance : S.IsLE (-1) := by
  haveI : A.IsLE 1 := inferInstance
  haveI : DA.IsLE 1 := inferInstance
  exact DerivedCategory.TStructure.t.isLE_shift DA 1 2 (-1) (by decide)

private def zeroData (i : ℤ) : (A.sc i).LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofZeros (A.sc i)
    (by
      change A.d ((ComplexShape.up ℤ).prev i) i = 0
      simp [A, CochainComplex.of.d])
    (by
      change A.d i ((ComplexShape.up ℤ).next i) = 0
      simp [A, CochainComplex.of.d])

private lemma rational_nonzero : ¬ IsZero Q := by
  intro h
  have hv := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) (h.eq_of_src (𝟙 Q) 0)
  change (1 : ℚ) = 0 at hv
  exact one_ne_zero hv

private def sourceChart (i : ℤ) (hi : i ≤ 1) :
    (DerivedCategory.homologyFunctor C i).obj DA ≅ Q :=
  (DerivedCategory.homologyFunctorFactors C i).app A ≪≫
    (zeroData i).homologyIso ≪≫
    eqToIso (by change term i = Q; exact ite_eq_left hi)

private def shiftedTailChart (i : ℤ) (hi : i ≤ -1) :
    (DerivedCategory.homologyFunctor C i).obj Tail ≅ Q :=
  (DerivedCategory.homologyFunctor C i).mapIso
      (asIso ((DerivedCategory.TStructure.t.truncLEι (-1)).app S)) ≪≫
    ((DerivedCategory.homologyFunctor C 0).shiftIso 2 i (i + 2) (by omega)).app DA ≪≫
    sourceChart (i + 2) (by omega)

private lemma tail_homology_nonzero (i : ℤ) (hi : i ≤ -1) :
    ¬ IsZero ((DerivedCategory.homologyFunctor C i).obj Tail) := by
  intro h
  exact rational_nonzero ((shiftedTailChart i hi).isZero_iff.mp h)

private lemma tail_not_bounded_below (a : ℤ) : ¬ Tail.IsGE a := by
  intro h
  letI := h
  let i : ℤ := min (a - 1) (-1)
  have hi : i < a := by dsimp only [i]; omega
  exact tail_homology_nonzero i (by dsimp only [i]; omega)
    (DerivedCategory.isZero_of_isGE Tail a i hi)

/-- The actual shifted and truncated object has nonzero cohomology in every
negative degree, so no lower cohomological bound exists. -/
example : (∀ i : ℤ, i ≤ -1 →
    ¬ IsZero ((DerivedCategory.homologyFunctor C i).obj Tail)) ∧
    (∀ a : ℤ, ¬ Tail.IsGE a) :=
  ⟨tail_homology_nonzero, tail_not_bounded_below⟩

/-- H³ and H⁴ vanish on the actual unbounded lower tail under the native
ordinary coefficient bound zero and the genuine universal derived unit. -/
example : IsZero ((DerivedCategory.homologyFunctor D 3).obj (R.obj Tail)) ∧
    IsZero ((DerivedCategory.homologyFunctor D 4).obj (R.obj Tail)) :=
  F.isZero_homology_three_and_four_rightDerived_truncLE_shift_two 0 finite_dimension
    ρ ι resolution_quasiIso R ε DA (by decide)

/-- The degree-four theorem also accepts the weaker uniform bound four;
it makes no generic degree-three claim at that bound. -/
example : IsZero ((DerivedCategory.homologyFunctor D 4).obj (R.obj Tail)) :=
  F.isZero_homology_four_rightDerived_truncLE_shift_two 4 finite_dimension_four
    ρ ι resolution_quasiIso R ε DA (by decide)

/-- The general upper-tail law applies to this same actual object without
adding any lower boundedness assumption. -/
example : IsZero ((DerivedCategory.homologyFunctor D 7).obj (R.obj Tail)) := by
  have hTail : Tail.IsLE (-1) := inferInstance
  exact F.isZero_homology_rightDerived_above_upper_bound 0 finite_dimension
    ρ ι resolution_quasiIso R ε Tail (-1) 7 hTail (by omega)

end MathlibExtTest.FiniteCohomologicalDimensionTail
