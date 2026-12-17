/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Exact functors and the original bounded right-derived unit

An additive functor preserving homology preserves the native injective
replacement quasi-isomorphism of every bounded-below cochain complex.
Naturality of the original derived unit therefore makes that unit an
isomorphism, without a supplied model or a chosen comparison isomorphism.

The resulting natural isomorphism retains the original unit and commutes
with all cochain maps and additive coefficient transformations. Its homology
reader computes the derived value as the functor applied to original homology.
For a faithful such functor this also reflects vanishing in each degree.

Preservation of homology is supplied in particular by preservation of finite
limits and finite colimits. The statements below concern exact functors;
they do not impose an exactness assumption on a separate sections functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD wC wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- An exact functor's original derived unit is an Iso on every bounded-below complex. -/
theorem rightDerivedFunctorPlusUnit_isIso_of_preservesHomology
    (A : CochainComplex.Plus C) :
    IsIso (F.rightDerivedFunctorPlusUnit.app A) := by
  obtain ⟨n, hn⟩ := A.property
  letI : A.obj.IsStrictlyGE n := hn
  obtain ⟨J, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective A n
  let I := (InjectiveObject.ι C).mapCochainComplexPlus.obj J
  haveI : QuasiIso i.hom := hi
  have hFi : CochainComplex.Plus.quasiIso D (F.mapCochainComplexPlus.map i) := by
    change QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map i.hom)
    infer_instance
  letI : IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i)) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso D) _ hFi
  letI : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) i hi
  letI : IsIso (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i)) := by
    infer_instance
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app I) := by
    change IsIso (F.rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj J))
    infer_instance
  have h := F.rightDerivedFunctorPlusUnit.naturality i
  change DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i) ≫
      F.rightDerivedFunctorPlusUnit.app I =
    F.rightDerivedFunctorPlusUnit.app A ≫
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i) at h
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app A ≫
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i)) := by
    rw [← h]
    infer_instance
  exact IsIso.of_isIso_comp_right (F.rightDerivedFunctorPlusUnit.app A)
    (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i))

/-- The natural comparison for an exact functor is the original right-derived unit. -/
def rightDerivedFunctorPlusExactIso :
    F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ≅
      DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus :=
  NatIso.ofComponents (fun A => by
    letI : IsIso (F.rightDerivedFunctorPlusUnit.app A) :=
      rightDerivedFunctorPlusUnit_isIso_of_preservesHomology F A
    exact asIso (F.rightDerivedFunctorPlusUnit.app A))
    (fun f => F.rightDerivedFunctorPlusUnit.naturality f)

/-- The forward component is exactly the native unit on the original cochain complex. -/
@[simp]
theorem rightDerivedFunctorPlusExactIso_hom_app (A : CochainComplex.Plus C) :
    (rightDerivedFunctorPlusExactIso F).hom.app A =
      F.rightDerivedFunctorPlusUnit.app A := rfl

/-- The inverse comparison retains the native unit's inverse identity. -/
@[reassoc (attr := simp)]
theorem rightDerivedFunctorPlusExactIso_inv_app_unit (A : CochainComplex.Plus C) :
    (rightDerivedFunctorPlusExactIso F).inv.app A ≫
        F.rightDerivedFunctorPlusUnit.app A = 𝟙 _ := by
  simpa only [rightDerivedFunctorPlusExactIso_hom_app] using
    NatIso.inv_hom_id_app (rightDerivedFunctorPlusExactIso F) A

/-- Every original cochain map commutes with the exact functor's inverse computation. -/
@[reassoc]
theorem rightDerivedFunctorPlusExactIso_naturality
    (A B : CochainComplex.Plus C) (f : A ⟶ B) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f) ≫
        (rightDerivedFunctorPlusExactIso F).inv.app B =
      (rightDerivedFunctorPlusExactIso F).inv.app A ≫
        DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map f) :=
  (rightDerivedFunctorPlusExactIso F).inv.naturality f

/-- Additive coefficient transformations commute with the same native computation. -/
@[reassoc]
theorem rightDerivedFunctorPlusExactIso_coefficient_naturality
    {G : C ⥤ D} [G.Additive] [G.PreservesHomology] (τ : F ⟶ G)
    (A : CochainComplex.Plus C) :
    τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj A) ≫
        (rightDerivedFunctorPlusExactIso G).inv.app A =
      (rightDerivedFunctorPlusExactIso F).inv.app A ≫
        DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app A) := by
  letI : IsIso (G.rightDerivedFunctorPlusUnit.app A) :=
    rightDerivedFunctorPlusUnit_isIso_of_preservesHomology G A
  apply (cancel_mono (G.rightDerivedFunctorPlusUnit.app A)).mp
  simp only [Category.assoc, rightDerivedFunctorPlusExactIso_inv_app_unit,
    Category.comp_id]
  rw [← CategoryTheory.NatTrans.rightDerivedFunctorPlus_fac_app τ A,
    ← Category.assoc, rightDerivedFunctorPlusExactIso_inv_app_unit, Category.id_comp]

/-- Derived homology of an exact functor is that functor applied to original homology. -/
def rightDerivedFunctorPlusExactHomologyIso
    (A : CochainComplex.Plus C) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj A)) ≅
      F.obj (A.obj.homology n) :=
  (DerivedCategory.Plus.homologyFunctor D n).mapIso
      ((rightDerivedFunctorPlusExactIso F).app A).symm ≪≫
    (DerivedCategory.homologyFunctor D n).mapIso
      ((DerivedCategory.Plus.QCompιIso D).app (F.mapCochainComplexPlus.obj A)) ≪≫
    (DerivedCategory.homologyFunctorFactors D n).app
      ((F.mapHomologicalComplex (.up ℤ)).obj A.obj) ≪≫
    (A.obj.sc n).mapHomologyIso F

/-- Vanishing of original homology gives vanishing of the same derived homology. -/
theorem isZero_rightDerivedFunctorPlus_homology_of_preservesHomology
    (A : CochainComplex.Plus C) (n : ℤ) (h : IsZero (A.obj.homology n)) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj A))) :=
  (F.map_isZero h).of_iso (rightDerivedFunctorPlusExactHomologyIso F A n)

/-- A faithful exact functor reflects original homology vanishing through its derived value. -/
theorem isZero_rightDerivedFunctorPlus_homology_iff_of_faithful
    [F.Faithful] (A : CochainComplex.Plus C) (n : ℤ) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj A))) ↔
      IsZero (A.obj.homology n) := by
  refine ⟨fun h => ?_, isZero_rightDerivedFunctorPlus_homology_of_preservesHomology F A n⟩
  have hF : IsZero (F.obj (A.obj.homology n)) :=
    h.of_iso (rightDerivedFunctorPlusExactHomologyIso F A n).symm
  apply IsZero.iff_id_eq_zero.mpr
  apply F.map_injective
  simpa only [F.map_id, F.map_zero] using IsZero.iff_id_eq_zero.mp hF

end CategoryTheory.Functor
