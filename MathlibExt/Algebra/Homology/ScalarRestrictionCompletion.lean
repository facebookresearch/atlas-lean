/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialCompletionCoefficients
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Scalar restriction preserves the actual completion comparison

Restriction along a ring homomorphism retains the underlying degree modules
and is exact. Its native countable product and sequential limit preservation
lift degreewise to cochain complexes. Thus the canonical limit and holim
coefficient comparisons are isomorphisms, and both directions preserve the
same actual limit-to-holim map. The ground ring and carrier universes are
independent; flatness of the target ring is not used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uR uS w

namespace ModuleCat.ScalarRestrictionCompletion

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] (f : R →+* S)
local notation "F" => (ModuleCat.restrictScalars.{w} f).mapHomologicalComplex (.up ℤ)

private instance restriction_preserves_nat_products :
    PreservesLimitsOfShape (Discrete ℕ) (ModuleCat.restrictScalars.{w} f) where
  preservesLimit := fun {K} => by infer_instance

private instance restriction_preserves_sequential_limits :
    PreservesLimitsOfShape ℕᵒᵖ (ModuleCat.restrictScalars.{w} f) where
  preservesLimit := fun {K} => by infer_instance

private instance cochain_preserves_nat_products : PreservesLimitsOfShape (Discrete ℕ) F :=
  HomologicalComplex.preservesLimitsOfShape_of_eval F (fun n => by
    change PreservesLimitsOfShape (Discrete ℕ)
      (HomologicalComplex.eval (ModuleCat.{w} S) (.up ℤ) n ⋙
        ModuleCat.restrictScalars.{w} f)
    infer_instance)

private instance cochain_preserves_sequential_limits : PreservesLimitsOfShape ℕᵒᵖ F :=
  HomologicalComplex.preservesLimitsOfShape_of_eval F (fun n => by
    change PreservesLimitsOfShape ℕᵒᵖ
      (HomologicalComplex.eval (ModuleCat.{w} S) (.up ℤ) n ⋙
        ModuleCat.restrictScalars.{w} f)
    infer_instance)

variable (A : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{w} S) ℤ)

/-- The native scalar-restriction comparison of actual sequential cochain limits. -/
def limitIso : F.obj (limit A) ≅ limit (A ⋙ F) :=
  CochainComplex.sequentialLimitCoefficientIso (ModuleCat.restrictScalars.{w} f) A

/-- The actual native scalar-restriction isomorphism of shifted-cone homotopy limits. -/
def holimIso :
    F.obj (CochainComplex.sequentialHomotopyLimit A) ≅
      CochainComplex.sequentialHomotopyLimit (A ⋙ F) :=
  CochainComplex.sequentialHomotopyLimitCoefficientIso
    (ModuleCat.restrictScalars.{w} f) A

/-- The actual completion map is preserved by the two earned scalar-restriction comparisons. -/
@[reassoc]
theorem comparison :
    F.map (CochainComplex.sequentialLimitToHomotopyLimit A) ≫ (holimIso f A).hom =
      (limitIso f A).hom ≫ CochainComplex.sequentialLimitToHomotopyLimit (A ⋙ F) :=
  CochainComplex.sequentialLimitToHomotopyLimit_coefficient_isos
    (ModuleCat.restrictScalars.{w} f) A

/-- The inverse scalar comparisons preserve the same map in reverse. -/
@[reassoc]
theorem comparison_inverse :
    (limitIso f A).inv ≫ F.map (CochainComplex.sequentialLimitToHomotopyLimit A) =
      CochainComplex.sequentialLimitToHomotopyLimit (A ⋙ F) ≫ (holimIso f A).inv :=
  CochainComplex.sequentialLimitToHomotopyLimit_coefficient_inverse
    (ModuleCat.restrictScalars.{w} f) A

/-- The actual first holim coordinate is the native restricted product comparison. -/
@[reassoc]
theorem holimIso_first (n : ℤ) :
    (holimIso f A).hom.f n ≫
        CochainComplex.sequentialHomotopyLimitFirst (A ⋙ F) n =
      (ModuleCat.restrictScalars.{w} f).map
        (CochainComplex.sequentialHomotopyLimitFirst A n) ≫
      (piComparison F (fun k : ℕ => A.obj (Opposite.op k))).f n := by
  simpa only [holimIso, CochainComplex.sequentialHomotopyLimitCoefficientIso_hom] using
    CochainComplex.sequentialHomotopyLimitCoefficientMap_first
      (ModuleCat.restrictScalars.{w} f) A n

end ModuleCat.ScalarRestrictionCompletion
