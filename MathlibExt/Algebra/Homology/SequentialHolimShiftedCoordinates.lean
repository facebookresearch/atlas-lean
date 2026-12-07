/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitNaturality
public meta import Lean.Elab.Tactic.Omega

/-!
# Naturality of the actual shifted-cone holim projections

The original unshifted cone projection equations retain their literal indices
after the native shift by minus one. Strict tower maps and additive coefficient
maps therefore commute with both actual holim projections, with the same
native product map or product comparison at the indicated degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.NativeSequentialHolimCoordinates

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  [HasCountableProducts (CochainComplex C ℤ)]

/-- A strict tower map preserves the first actual shifted-cone projection. -/
@[reassoc]
theorem map_first {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : A ⟶ B) (i : ℤ) :
    (sequentialHomotopyLimitMap a).f i ≫ sequentialHomotopyLimitFirst B i =
      sequentialHomotopyLimitFirst A i ≫ (sequentialProductMap a).f i := by
  change (sequentialHomotopyLimitConeMap a).f (i - 1) ≫
      (mappingCone.fst (sequentialDifference B)).1.v (i - 1) i (by omega) = _
  simpa only [sequentialHomotopyLimitFirst] using
    sequentialHomotopyLimitConeMap_first a (i - 1) i (by omega)

/-- The second actual shifted-cone projection preserves its native i-1 index. -/
@[reassoc]
theorem map_second {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : A ⟶ B) (i : ℤ) :
    (sequentialHomotopyLimitMap a).f i ≫ sequentialHomotopyLimitSecond B i =
      sequentialHomotopyLimitSecond A i ≫ (sequentialProductMap a).f (i - 1) := by
  change (sequentialHomotopyLimitConeMap a).f (i - 1) ≫
      (mappingCone.snd (sequentialDifference B)).v (i - 1) (i - 1) (add_zero _) = _
  simpa only [sequentialHomotopyLimitSecond] using
    sequentialHomotopyLimitConeMap_second a (i - 1)

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]
  [HasCountableProducts (CochainComplex D ℤ)] (F : C ⥤ D) [F.Additive]

/-- The native coefficient map preserves the first actual holim projection
through the original degree-i product comparison. -/
@[reassoc]
theorem coefficient_first (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    (sequentialHomotopyLimitCoefficientMap F A).f i ≫
        sequentialHomotopyLimitFirst (A ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) i =
      F.map (sequentialHomotopyLimitFirst A i) ≫
        (piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ))
          (fun n : ℕ => A.obj (Opposite.op n))).f i := by
  simp only [sequentialHomotopyLimitCoefficientMap, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f, Category.id_comp]
  change (sequentialHomotopyLimitConeCoefficientMap F A).f (i - 1) ≫
      (mappingCone.fst
        (sequentialDifference (A ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)))).1.v
          (i - 1) i (by omega) = _
  simpa only [sequentialHomotopyLimitFirst] using
    sequentialHomotopyLimitConeCoefficientMap_first F A (i - 1) i (by omega)

/-- The second coefficient projection uses the same native product comparison
in the actual adjacent degree i-1. -/
@[reassoc]
theorem coefficient_second (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    (sequentialHomotopyLimitCoefficientMap F A).f i ≫
        sequentialHomotopyLimitSecond (A ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) i =
      F.map (sequentialHomotopyLimitSecond A i) ≫
        (piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ))
          (fun n : ℕ => A.obj (Opposite.op n))).f (i - 1) := by
  simp only [sequentialHomotopyLimitCoefficientMap, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f, Category.id_comp]
  change (sequentialHomotopyLimitConeCoefficientMap F A).f (i - 1) ≫
      (mappingCone.snd
        (sequentialDifference (A ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)))).v
          (i - 1) (i - 1) (add_zero _) = _
  simpa only [sequentialHomotopyLimitSecond] using
    sequentialHomotopyLimitConeCoefficientMap_second F A (i - 1)

end Coefficients

end CochainComplex.NativeSequentialHolimCoordinates
