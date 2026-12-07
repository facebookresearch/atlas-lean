/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.InverseSystemDerivedCoefficients
public import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Actual bounded coefficient descent of native holim and derived limit

Exact additive coefficients and native bounded localization give actual
coefficient functors on the coefficient and inverse-system derived categories.
The original cone/product coefficient map is restricted to bounded system
complexes and descended by the native natural-transformation lift. Its factor
equation records exactly the original cochain map.

Conjugating this descended map by the earned right-derived-limit/holim
comparisons gives a coefficient-natural map on actual derived inverse limits.
Preservation of the actual countable complex products earns its isomorphism
conclusion. On injective system models, the same coefficient square also earns
quasi-isomorphy of the actual strict-limit coefficient map. No composite-derived
functor identification or desired coefficient comparison is supplied as a hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.InverseSystemHolimCoefficientDescent

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [EnoughInjectives C] [HasCountableProducts (CochainComplex C ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex C ℤ)]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  [EnoughInjectives D] [HasCountableProducts (CochainComplex D ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex D ℤ)]
  [HasDerivedCategory C] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)] [HasDerivedCategory (ℕᵒᵖ ⥤ D)]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : EnoughInjectives (ℕᵒᵖ ⥤ D) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

abbrev coefficientQ := G.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q
abbrev systemQ := (SequentialCoefficient.towerFunctor G).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q

/-- Exact coefficients invert actual bounded cochain quasi-isomorphisms. -/
theorem coefficientQ_inverts :
    (CochainComplex.Plus.quasiIso C).IsInvertedBy (coefficientQ G) := by
  intro K L a ha
  haveI : QuasiIso a.hom := ha
  haveI : QuasiIso (G.mapCochainComplexPlus.map a).hom := inferInstance
  exact Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso D)
    (G.mapCochainComplexPlus.map a) (by assumption)

/-- The actual whiskered exact coefficients invert system quasi-isomorphisms. -/
theorem systemQ_inverts :
    (CochainComplex.Plus.quasiIso (ℕᵒᵖ ⥤ C)).IsInvertedBy (systemQ G) := by
  intro K L a ha
  haveI : QuasiIso a.hom := ha
  haveI : QuasiIso ((SequentialCoefficient.towerFunctor G).mapCochainComplexPlus.map a).hom :=
    inferInstance
  exact Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso (ℕᵒᵖ ⥤ D))
    ((SequentialCoefficient.towerFunctor G).mapCochainComplexPlus.map a) (by assumption)

/-- Actual bounded derived coefficient transport is the native localization lift. -/
def derivedCoefficient : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D :=
  Localization.lift (coefficientQ G) (coefficientQ_inverts G) DerivedCategory.Plus.Q

def coefficientFactor : DerivedCategory.Plus.Q ⋙ derivedCoefficient G ≅ coefficientQ G :=
  Localization.Lifting.iso DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C)
    (coefficientQ G) (derivedCoefficient G)

/-- Actual bounded inverse-system coefficient transport uses the same native lift. -/
def derivedSystem : DerivedCategory.Plus (ℕᵒᵖ ⥤ C) ⥤ DerivedCategory.Plus (ℕᵒᵖ ⥤ D) :=
  Localization.lift (systemQ G) (systemQ_inverts G) DerivedCategory.Plus.Q

def systemFactor : DerivedCategory.Plus.Q ⋙ derivedSystem G ≅ systemQ G :=
  Localization.Lifting.iso DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso (ℕᵒᵖ ⥤ C))
    (systemQ G) (derivedSystem G)

/-- The actual cone/product coefficient map on bounded system complexes. -/
def nativeMap : InverseSystemHolimPlus.functor (C := C) ⋙ G.mapCochainComplexPlus ⟶
    (SequentialCoefficient.towerFunctor G).mapCochainComplexPlus ⋙
      InverseSystemHolimPlus.functor (C := D) where
  app K := ObjectProperty.homMk
    (sequentialHomotopyLimitCoefficientMap G (InverseSystemInjectiveModels.tower K.obj))
  naturality {K L} a := by
    ext i
    exact congrArg (fun f => f.f i)
      (sequentialHomotopyLimitCoefficientMap_naturality G
        (InverseSystemInjectiveModels.towerMap a.hom))

abbrev leftQ := InverseSystemHolimPlus.functor (C := C) ⋙ coefficientQ G
abbrev rightQ := (SequentialCoefficient.towerFunctor G).mapCochainComplexPlus ⋙
  InverseSystemDerivedHolimPlus.holimQ (C := D)
abbrev leftDerived := InverseSystemDerivedHolimPlus.derivedHolim (C := C) ⋙ derivedCoefficient G
abbrev rightDerived := derivedSystem G ⋙ InverseSystemDerivedHolimPlus.derivedHolim (C := D)

/-- The native left localization factor uses the original coefficient and holim factors. -/
def leftFactor : DerivedCategory.Plus.Q ⋙ leftDerived G ≅ leftQ G :=
  (Functor.associator DerivedCategory.Plus.Q
    (InverseSystemDerivedHolimPlus.derivedHolim (C := C)) (derivedCoefficient G)).symm ≪≫
    isoWhiskerRight (InverseSystemDerivedHolimPlus.holimFactor (C := C)) (derivedCoefficient G) ≪≫
    Functor.associator (InverseSystemHolimPlus.functor (C := C)) DerivedCategory.Plus.Q
      (derivedCoefficient G) ≪≫
    isoWhiskerLeft (InverseSystemHolimPlus.functor (C := C)) (coefficientFactor G)

/-- The native right localization factor retains actual coefficient system transport. -/
def rightFactor : DerivedCategory.Plus.Q ⋙ rightDerived G ≅ rightQ G :=
  (Functor.associator DerivedCategory.Plus.Q (derivedSystem G)
    (InverseSystemDerivedHolimPlus.derivedHolim (C := D))).symm ≪≫
    isoWhiskerRight (systemFactor G) (InverseSystemDerivedHolimPlus.derivedHolim (C := D)) ≪≫
    Functor.associator (SequentialCoefficient.towerFunctor G).mapCochainComplexPlus
      DerivedCategory.Plus.Q (InverseSystemDerivedHolimPlus.derivedHolim (C := D)) ≪≫
    isoWhiskerLeft (SequentialCoefficient.towerFunctor G).mapCochainComplexPlus
      (InverseSystemDerivedHolimPlus.holimFactor (C := D))

local instance leftLifting : Localization.Lifting DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso (ℕᵒᵖ ⥤ C)) (leftQ G) (leftDerived G) := ⟨leftFactor G⟩
local instance rightLifting : Localization.Lifting DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso (ℕᵒᵖ ⥤ C)) (rightQ G) (rightDerived G) := ⟨rightFactor G⟩

/-- The original native map descends by the native natural-transformation lift. -/
def derivedNativeMap : leftDerived G ⟶ rightDerived G :=
  Localization.liftNatTrans DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso (ℕᵒᵖ ⥤ C)) (leftQ G) (rightQ G)
    (leftDerived G) (rightDerived G) (Functor.whiskerRight (nativeMap G) DerivedCategory.Plus.Q)

/-- This actual descent reads precisely as the original native cone/product map. -/
@[reassoc]
theorem derivedNativeMap_factor (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) :
    (derivedNativeMap G).app (DerivedCategory.Plus.Q.obj K) ≫ (rightFactor G).hom.app K =
      (leftFactor G).hom.app K ≫ DerivedCategory.Plus.Q.map ((nativeMap G).app K) := by
  rw [derivedNativeMap, Localization.liftNatTrans_app]
  simp only [Localization.Lifting.iso, NatTrans.whiskerRight_app, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]

/-- Actual bounded derived-system morphisms commute with this descended map. -/
@[reassoc]
theorem derivedNativeMap_naturality {K L : DerivedCategory.Plus (ℕᵒᵖ ⥤ C)} (a : K ⟶ L) :
    (leftDerived G).map a ≫ (derivedNativeMap G).app L =
      (derivedNativeMap G).app K ≫ (rightDerived G).map a :=
  (derivedNativeMap G).naturality a

/-- The actual coefficient-natural map on native right-derived inverse limits
is obtained from the earned holim comparisons and that actual native descent. -/
def derivedLimitMap : InverseSystemDerivedHolimPlus.derivedLimit (C := C) ⋙ derivedCoefficient G ⟶
    derivedSystem G ⋙ InverseSystemDerivedHolimPlus.derivedLimit (C := D) :=
  Functor.whiskerRight (InverseSystemDerivedHolimPlus.comparison (C := C)) (derivedCoefficient G) ≫
    derivedNativeMap G ≫
    Functor.whiskerLeft (derivedSystem G) (InverseSystemDerivedHolimPlus.comparisonIso (C := D)).inv

def leftLimitFactor (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) :=
  (derivedCoefficient G).map ((InverseSystemDerivedHolimPlus.comparison (C := C)).app
    (DerivedCategory.Plus.Q.obj K)) ≫ (leftFactor G).hom.app K

def rightLimitFactor (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) :=
  (InverseSystemDerivedHolimPlus.comparison (C := D)).app
    ((derivedSystem G).obj (DerivedCategory.Plus.Q.obj K)) ≫ (rightFactor G).hom.app K

/-- The actual derived-limit coefficient map reads through the original
cochain holim coefficient map under its earned comparison factors. -/
@[reassoc]
theorem derivedLimitMap_factor (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) :
    (derivedLimitMap G).app (DerivedCategory.Plus.Q.obj K) ≫ rightLimitFactor G K =
      leftLimitFactor G K ≫ DerivedCategory.Plus.Q.map ((nativeMap G).app K) := by
  simp only [derivedLimitMap, leftLimitFactor, rightLimitFactor, NatTrans.comp_app,
    NatTrans.whiskerLeft_app, NatTrans.whiskerRight_app, Category.assoc,
    InverseSystemDerivedHolimPlus.comparisonIso, asIso_inv,
    IsIso.inv_hom_id_assoc, derivedNativeMap_factor]

section ProductPreservation

variable [PreservesLimitsOfShape (Discrete ℕ) (G.mapHomologicalComplex (ComplexShape.up ℤ))]

/-- Countable product preservation earns isomorphy of the actual native map
at every actual bounded system complex. -/
instance nativeMap_app_isIso (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) :
    IsIso ((nativeMap G).app K) := by
  apply isIso_of_fully_faithful (CochainComplex.Plus.ι D)
  change IsIso (sequentialHomotopyLimitCoefficientMap G (InverseSystemInjectiveModels.tower K.obj))
  infer_instance

instance derivedNativeMap_app_Q_isIso (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) :
    IsIso ((derivedNativeMap G).app (DerivedCategory.Plus.Q.obj K)) := by
  have he : (derivedNativeMap G).app (DerivedCategory.Plus.Q.obj K) =
      (leftFactor G).hom.app K ≫ DerivedCategory.Plus.Q.map ((nativeMap G).app K) ≫
        (rightFactor G).inv.app K := by
    apply (cancel_mono ((rightFactor G).hom.app K)).1
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, derivedNativeMap_factor]
  rw [he]
  infer_instance

/-- Essential surjectivity of actual bounded localization earns the global
isomorphism; no component of the desired descended map is assumed invertible. -/
instance derivedNativeMap_app_isIso (K : DerivedCategory.Plus (ℕᵒᵖ ⥤ C)) :
    IsIso ((derivedNativeMap G).app K) := by
  let Q := DerivedCategory.Plus.Q (C := ℕᵒᵖ ⥤ C)
  haveI : Q.EssSurj := Localization.essSurj Q (CochainComplex.Plus.quasiIso (ℕᵒᵖ ⥤ C))
  let e := Q.objObjPreimageIso K
  have he : (derivedNativeMap G).app K = (leftDerived G).map e.inv ≫
      (derivedNativeMap G).app (Q.obj (Q.objPreimage K)) ≫ (rightDerived G).map e.hom := by
    apply (cancel_epi ((leftDerived G).map e.hom)).1
    simp only [← Functor.map_comp_assoc, Iso.hom_inv_id, Functor.map_id, Category.id_comp,
      (derivedNativeMap G).naturality]
  rw [he]
  infer_instance

/-- The same condition earns isomorphy of the actual right-derived-limit coefficient map. -/
instance derivedLimitMap_app_isIso (K : DerivedCategory.Plus (ℕᵒᵖ ⥤ C)) :
    IsIso ((derivedLimitMap G).app K) := by
  dsimp only [derivedLimitMap, NatTrans.comp_app, NatTrans.whiskerLeft_app,
    NatTrans.whiskerRight_app]
  infer_instance

/-- On actual injective system models the coefficient square also earns
quasi-isomorphy of the original strict-limit coefficient map. -/
theorem strict_coefficient_quasiIso_of_injective (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ)
    [∀ i : ℤ, Injective (I.X i)] :
    QuasiIso (limit.post (InverseSystemInjectiveModels.tower I)
      (G.mapHomologicalComplex (ComplexShape.up ℤ))) := by
  let K := InverseSystemInjectiveModels.tower I
  let L := K ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ)
  haveI : QuasiIso (SequentialStrictHolimComparison.comparison K) :=
    SequentialStrictHolimComparison.quasiIso_of_epi K (InverseSystemInjectiveModels.injective_difference_epi I)
  haveI : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (SequentialStrictHolimComparison.comparison K)) := inferInstance
  haveI : QuasiIso (SequentialStrictHolimComparison.comparison L) :=
    SequentialStrictHolimComparison.quasiIso_of_epi L
      (epi_sequentialDifference_of_degree_sections L
        (InverseSystemDerivedCoefficients.mappedDegreeSections G I)
        (InverseSystemDerivedCoefficients.mappedDegreeSections_id G I))
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hn := congrArg (fun f => homologyMap f i) (SequentialStrictHolimComparison.coefficient_naturality G K)
  simp only [homologyMap_comp] at hn
  have he : homologyMap (limit.post K (G.mapHomologicalComplex (ComplexShape.up ℤ))) i =
      homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (SequentialStrictHolimComparison.comparison K)) i ≫
      homologyMap (sequentialHomotopyLimitCoefficientMap G K) i ≫
      inv (homologyMap (SequentialStrictHolimComparison.comparison L) i) := by
    apply (cancel_mono (homologyMap (SequentialStrictHolimComparison.comparison L) i)).1
    calc
      _ = homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (SequentialStrictHolimComparison.comparison K)) i ≫
          homologyMap (sequentialHomotopyLimitCoefficientMap G K) i := hn.symm
      _ = _ := by simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [he]
  infer_instance

end ProductPreservation

end CochainComplex.InverseSystemHolimCoefficientDescent
