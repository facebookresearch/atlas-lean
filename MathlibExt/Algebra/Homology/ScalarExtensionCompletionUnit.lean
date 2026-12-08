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
# Scalar-extension units and completion comparisons

For a ring homomorphism f : R → S, the scalar-extension adjunction has
unit X → restrict(S ⊗_R X), given by x ↦ 1 ⊗ x.
Applying this unit in each degree gives a natural map of cochain complexes.

If S is finite projective over R, this map commutes with inverse-limit
and sequential homotopy-limit comparisons, including the comparison
from the inverse limit to the homotopy limit and the Milnor sequence maps.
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

/-- The scalar-extension adjunction unit applied degreewise to a cochain complex. -/
def unitComplex : 𝟭 (CochainComplex C ℤ) ⟶ F :=
  (Functor.mapHomologicalComplexIdIso C (.up ℤ)).inv ≫ η.mapHomologicalComplex (.up ℤ)

/-- The degree-n component is the adjunction unit on the degree-n object. -/
@[simp]
theorem unitComplex_f (K : CochainComplex C ℤ) (n : ℤ) :
    ((unitComplex f).app K).f n = η.app (K.X n) := by
  simp only [unitComplex, NatTrans.comp_app, HomologicalComplex.comp_f,
    NatTrans.mapHomologicalComplex_app_f, Functor.mapHomologicalComplexIdIso_inv_app_f,
    Category.id_comp]

variable (A : ℕᵒᵖ ⥤ CochainComplex C ℤ)

/-- The degreewise unit commutes with the inverse-limit comparison. -/
@[reassoc]
theorem limit_unit_square :
    (unitComplex f).app (limit A) ≫ limit.post A F =
      lim.map (Functor.whiskerLeft A (unitComplex f)) := by
  apply limit.hom_ext
  intro k
  rw [Category.assoc, limit.post_π, limMap_π]
  exact ((unitComplex f).naturality (limit.π A k)).symm

/-- The map on homotopy limits induced by the degreewise scalar-extension unit. -/
def holimUnit :
    CochainComplex.sequentialHomotopyLimit A ⟶
      CochainComplex.sequentialHomotopyLimit (A ⋙ F) :=
  (unitComplex f).app (CochainComplex.sequentialHomotopyLimit A) ≫
    CochainComplex.sequentialHomotopyLimitCoefficientMap Ω A

/-- The scalar-extension unit commutes with the map from the inverse limit to the homotopy limit. -/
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

/-- The scalar-extension unit commutes with the coefficient maps of the Milnor sequence. -/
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
