/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.InverseSystemHolimPlus
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# Actual bounded right-derived inverse limit and native holim descent

The native bounded right-derived functor of inverse limit has its actual native
unit from the strict-limit complex. The native holim functor inverts actual
quasi-isomorphisms under AB4Star and therefore descends through the native
bounded derived localization.

The actual strict-limit comparison gives the unit for that holim descent.
On native bounded injective models it is invertible by the actual product
difference epimorphism and acyclic quotient certificate. Native injective
derivability then proves that holim descent is a right-derived functor, and the
native right-derived universal map earns their natural isomorphism. No desired
derived-limit/holim isomorphism is supplied as an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.InverseSystemDerivedHolimPlus

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [EnoughInjectives C] [HasCountableProducts (CochainComplex C ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex C ℤ)]
  [HasDerivedCategory C] [HasDerivedCategory (ℕᵒᵖ ⥤ C)]

local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

abbrev limitFunctor : (ℕᵒᵖ ⥤ C) ⥤ C := lim (J := ℕᵒᵖ) (C := C)

/-- The actual native bounded right-derived inverse-limit functor. -/
abbrev derivedLimit : DerivedCategory.Plus (ℕᵒᵖ ⥤ C) ⥤ DerivedCategory.Plus C :=
  (limitFunctor (C := C)).rightDerivedFunctorPlus

abbrev strictQ : CochainComplex.Plus (ℕᵒᵖ ⥤ C) ⥤ DerivedCategory.Plus C :=
  (limitFunctor (C := C)).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q

/-- The actual native derived unit; it has no assumed invertibility. -/
abbrev unit : strictQ (C := C) ⟶ DerivedCategory.Plus.Q ⋙ derivedLimit (C := C) :=
  (limitFunctor (C := C)).rightDerivedFunctorPlusUnit

abbrev holimQ : CochainComplex.Plus (ℕᵒᵖ ⥤ C) ⥤ DerivedCategory.Plus C :=
  InverseSystemHolimPlus.functor (C := C) ⋙ DerivedCategory.Plus.Q

/-- The actual native strict-limit-to-holim map in the bounded cochain category. -/
def comparisonPlus (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) :
    (limitFunctor (C := C)).mapCochainComplexPlus.obj K ⟶ InverseSystemHolimPlus.object K :=
  ObjectProperty.homMk (InverseSystemInjectiveModels.comparison K.obj)

/-- Its actual native derived-category image is a natural transformation. -/
def comparisonQ : strictQ (C := C) ⟶ holimQ (C := C) where
  app K := DerivedCategory.Plus.Q.map (comparisonPlus K)
  naturality {K L} a := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply Functor.congr_map
    ext i
    exact congrArg (fun f => f.f i) (InverseSystemInjectiveModels.comparison_naturality a.hom)

/-- AB4Star and actual evaluation earn inversion of the bounded quasi-isomorphisms. -/
theorem holimQ_inverts :
    (CochainComplex.Plus.quasiIso (ℕᵒᵖ ⥤ C)).IsInvertedBy (holimQ (C := C)) := by
  intro K L a ha
  exact Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C)
    ((InverseSystemHolimPlus.functor (C := C)).map a)
    (InverseSystemHolimPlus.functor_quasiIso a ha)

/-- The actual holim derived descent is the native localization lift. -/
def derivedHolim : DerivedCategory.Plus (ℕᵒᵖ ⥤ C) ⥤ DerivedCategory.Plus C :=
  Localization.lift (holimQ (C := C)) (holimQ_inverts (C := C)) DerivedCategory.Plus.Q

/-- The native localization factor records the actual cochain map images. -/
def holimFactor : DerivedCategory.Plus.Q ⋙ derivedHolim (C := C) ≅ holimQ (C := C) :=
  Localization.Lifting.iso DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso (ℕᵒᵖ ⥤ C))
    (holimQ (C := C)) (derivedHolim (C := C))

/-- This is the actual strict comparison as a unit for the holim localization lift. -/
def holimUnit : strictQ (C := C) ⟶ DerivedCategory.Plus.Q ⋙ derivedHolim (C := C) :=
  comparisonQ (C := C) ≫ (holimFactor (C := C)).inv

/-- Injective inverse-system models make the actual comparison invertible. -/
instance injective_comparisonQ_isIso (I : CochainComplex.Plus (InjectiveObject (ℕᵒᵖ ⥤ C))) :
    IsIso ((comparisonQ (C := C)).app
      ((InjectiveObject.ι (ℕᵒᵖ ⥤ C)).mapCochainComplexPlus.obj I)) := by
  let J := (InjectiveObject.ι (ℕᵒᵖ ⥤ C)).mapCochainComplexPlus.obj I
  haveI : QuasiIso (InverseSystemInjectiveModels.comparison J.obj) :=
    InverseSystemInjectiveModels.comparison_quasiIso_of_injective J.obj
  change IsIso (DerivedCategory.Plus.Q.map (comparisonPlus J))
  exact Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C)
    (comparisonPlus J) (by assumption)

/-- The native injective derivability theorem earns the holim right-derived
property from those actual invertible model components. -/
instance derivedHolim_isRightDerived :
    (derivedHolim (C := C)).IsRightDerivedFunctor (holimUnit (C := C))
      (CochainComplex.Plus.quasiIso (ℕᵒᵖ ⥤ C)) :=
  (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus (limitFunctor (C := C)))
    .isRightDerivedFunctor_of_isIso (holimUnit (C := C)) (by
      intro I
      dsimp only [holimUnit, NatTrans.comp_app]
      infer_instance)

/-- The comparison is the actual native right-derived universal descent. -/
def comparison : derivedLimit (C := C) ⟶ derivedHolim (C := C) :=
  (derivedLimit (C := C)).rightDerivedDesc (unit (C := C))
    (CochainComplex.Plus.quasiIso (ℕᵒᵖ ⥤ C)) (derivedHolim (C := C)) (holimUnit (C := C))

/-- Uniqueness of native right-derived functors earns the natural isomorphism. -/
instance comparison_isIso : IsIso (comparison (C := C)) :=
  ((derivedLimit (C := C)).isRightDerivedFunctor_iff_isIso_rightDerivedDesc (unit (C := C))
    (CochainComplex.Plus.quasiIso (ℕᵒᵖ ⥤ C)) (derivedHolim (C := C)) (holimUnit (C := C))).mp inferInstance

def comparisonIso : derivedLimit (C := C) ≅ derivedHolim (C := C) := asIso (comparison (C := C))

/-- The actual native unit followed by derived descent reads as the original
actual strict-limit-to-holim comparison map. -/
@[reassoc]
theorem unit_comparison_factor (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) :
    (unit (C := C)).app K ≫ (comparison (C := C)).app (DerivedCategory.Plus.Q.obj K) ≫
        (holimFactor (C := C)).hom.app K = (comparisonQ (C := C)).app K := by
  rw [comparison, ← Category.assoc, Functor.rightDerived_fac_app, holimUnit, NatTrans.comp_app,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- Descent of an actual bounded cochain map is read through the actual
native holim map, not a selected map between abstract objects. -/
@[reassoc]
theorem derivedHolim_map_cochain {K L : CochainComplex.Plus (ℕᵒᵖ ⥤ C)} (a : K ⟶ L) :
    (derivedHolim (C := C)).map (DerivedCategory.Plus.Q.map a) ≫ (holimFactor (C := C)).hom.app L =
      (holimFactor (C := C)).hom.app K ≫
        DerivedCategory.Plus.Q.map ((InverseSystemHolimPlus.functor (C := C)).map a) :=
  (holimFactor (C := C)).hom.naturality a

/-- Actual bounded derived-category morphisms commute with the earned comparison. -/
@[reassoc]
theorem comparison_naturality {K L : DerivedCategory.Plus (ℕᵒᵖ ⥤ C)} (a : K ⟶ L) :
    (derivedLimit (C := C)).map a ≫ (comparison (C := C)).app L =
      (comparison (C := C)).app K ≫ (derivedHolim (C := C)).map a :=
  (comparison (C := C)).naturality a

end CochainComplex.InverseSystemDerivedHolimPlus
