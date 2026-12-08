/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveScalarExtension
public import MathlibExt.Algebra.Homology.SequentialHolimCoefficientTransformation
public import MathlibExt.Algebra.Homology.SequentialMilnorCoefficientNaturality
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Native scalar-extension units and actual completion comparisons

The unit is the native scalar-extension/restriction adjunction unit.
The source and target carrier height is max of the S-ring height and the
independent module height, as required by the native adjunction. Its
cochain map retains every original degree. Native product, limit-post and
holim coefficient maps preserve the same unit completion square and the
original Milnor maps; no output isomorphism is supplied as a unit.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uR uS v

namespace ModuleCat.ScalarExtensionCompletionUnit

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] (f : R →+* S)
  [Module.Finite R (FiniteProjectiveScalarExtension.scalarModule f)]
  [Module.Projective R (FiniteProjectiveScalarExtension.scalarModule f)]

local notation "C" => ModuleCat.{max uS v} R
local notation "Φ" => (ModuleCat.extendScalars f : C ⥤ ModuleCat.{max uS v} S)
local notation "ρ" => (ModuleCat.restrictScalars f : ModuleCat.{max uS v} S ⥤ C)
local notation "Ω" => Φ ⋙ ρ
local notation "F" => Ω.mapHomologicalComplex (.up ℤ)
local notation "η" => (ModuleCat.extendRestrictScalarsAdj f).unit

private instance restriction_preserves_limits : PreservesLimits ρ :=
  (ModuleCat.extendRestrictScalarsAdj f).rightAdjoint_preservesLimits

private instance cochain_preserves_products : PreservesLimitsOfShape (Discrete ℕ) F :=
  HomologicalComplex.preservesLimitsOfShape_of_eval F (fun n => by
    change PreservesLimitsOfShape (Discrete ℕ) (HomologicalComplex.eval C (.up ℤ) n ⋙ Ω)
    infer_instance)

private instance cochain_preserves_limits : PreservesLimitsOfShape ℕᵒᵖ F :=
  HomologicalComplex.preservesLimitsOfShape_of_eval F (fun n => by
    change PreservesLimitsOfShape ℕᵒᵖ (HomologicalComplex.eval C (.up ℤ) n ⋙ Ω)
    infer_instance)

/-- The actual native unit in every original cochain degree. -/
def unitComplex : 𝟭 (CochainComplex C ℤ) ⟶ F :=
  (Functor.mapHomologicalComplexIdIso C (.up ℤ)).inv ≫ η.mapHomologicalComplex (.up ℤ)

/-- Its original degree component is the native adjunction unit component. -/
@[simp]
theorem unitComplex_f (K : CochainComplex C ℤ) (n : ℤ) :
    ((unitComplex f).app K).f n = η.app (K.X n) := by
  simp only [unitComplex, NatTrans.comp_app, HomologicalComplex.comp_f,
    NatTrans.mapHomologicalComplex_app_f, Functor.mapHomologicalComplexIdIso_inv_app_f,
    Category.id_comp]

variable (A : ℕᵒᵖ ⥤ CochainComplex C ℤ)

/-- The actual unit and native limit-post map retain every tower projection. -/
@[reassoc]
theorem limit_unit_square :
    (unitComplex f).app (limit A) ≫ limit.post A F =
      lim.map (Functor.whiskerLeft A (unitComplex f)) := by
  apply limit.hom_ext
  intro k
  rw [Category.assoc, limit.post_π, limMap_π]
  exact ((unitComplex f).naturality (limit.π A k)).symm

/-- The actual unit on the original native holim, followed by the same
native coefficient comparison of the mapped tower. -/
def holimUnit :
    CochainComplex.sequentialHomotopyLimit A ⟶
      CochainComplex.sequentialHomotopyLimit (A ⋙ F) :=
  (unitComplex f).app (CochainComplex.sequentialHomotopyLimit A) ≫
    CochainComplex.sequentialHomotopyLimitCoefficientMap Ω A

/-- The original limit-to-holim map preserves the actual scalar unit,
through the native product and limit-post coefficient maps. -/
@[reassoc]
theorem completion_unit_square :
    CochainComplex.sequentialLimitToHomotopyLimit A ≫ holimUnit f A =
      lim.map (Functor.whiskerLeft A (unitComplex f)) ≫
        CochainComplex.sequentialLimitToHomotopyLimit (A ⋙ F) := by
  simp only [holimUnit, Category.assoc]
  rw [← Category.assoc,
    (unitComplex f).naturality (CochainComplex.sequentialLimitToHomotopyLimit A),
    Category.assoc, CochainComplex.sequentialLimitToHomotopyLimit_coefficient,
    ← Category.assoc, limit_unit_square, Category.assoc]

/-- The native scalar unit retains the actual Milnor injection and edge
through the two original coefficient sequence comparisons. -/
@[reassoc]
theorem milnor_unit_square (hA : Epi (sequentialDifference A)) (n : ℤ) :
    (sequentialMilnorShortComplex A hA (n - 1) n (by omega)).mapNatTrans η ≫
        HomologicalComplex.SequentialMilnorCoefficients.milnorMap Ω A hA n =
      HomologicalComplex.SequentialMilnorCoefficients.milnorMap (𝟭 C) A hA n ≫
        sequentialMilnorShortComplexMap
          (HomologicalComplex.SequentialMilnorCoefficients.difference_epi (𝟭 C) A hA)
          (HomologicalComplex.SequentialMilnorCoefficients.difference_epi Ω A hA)
          (Functor.whiskerLeft A (η.mapHomologicalComplex (.up ℤ))) (n - 1) n (by omega) :=
  HomologicalComplex.SequentialMilnorCoefficients.milnorMap_coefficient_naturality
    (𝟭 C) Ω η A hA n

end ModuleCat.ScalarExtensionCompletionUnit
