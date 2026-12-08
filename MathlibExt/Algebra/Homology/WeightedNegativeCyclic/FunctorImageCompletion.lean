/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialMilnorCoefficientSequence
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CompletionMilnor
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Exact functor images of negative-cyclic completion

Let Φ : ModuleCat R → D be an exact additive functor preserving
countable products and sequential limits. Apply Φ degreewise to a
negative-cyclic complex and its finite-column tower.

The image complex is isomorphic to the inverse limit of the mapped
columns and quasi-isomorphic to their sequential homotopy limit.
The induced Milnor sequence isomorphism identifies all three terms.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe uR uD vD

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FunctorImageCompletion

variable {R : Type uR} [CommRing R]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  (Φ : ModuleCat.{uR} R ⥤ D) [Φ.Additive]
  [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  [PreservesLimitsOfShape (Discrete ℕ) Φ] [PreservesLimitsOfShape ℕᵒᵖ Φ]
  {G : GradedMixed R} {p : ℤ} (M : NegativeCyclicModel G p)

local notation "F" => Φ.mapHomologicalComplex (.up ℤ)
local notation "A" => ColumnTower.tower M

private instance cochain_preserves_products : PreservesLimitsOfShape (Discrete ℕ) F :=
  HomologicalComplex.preservesLimitsOfShape_of_eval F (fun n => by
    change PreservesLimitsOfShape (Discrete ℕ)
      (HomologicalComplex.eval (ModuleCat.{uR} R) (.up ℤ) n ⋙ Φ)
    infer_instance)

private instance cochain_preserves_limits : PreservesLimitsOfShape ℕᵒᵖ F :=
  HomologicalComplex.preservesLimitsOfShape_of_eval F (fun n => by
    change PreservesLimitsOfShape ℕᵒᵖ
      (HomologicalComplex.eval (ModuleCat.{uR} R) (.up ℤ) n ⋙ Φ)
    infer_instance)

/-- The finite-column tower with Φ applied degreewise to its objects and bonding maps. -/
def tower : ℕᵒᵖ ⥤ CochainComplex (D) ℤ := A ⋙ F

/-- The sequential homotopy limit of the mapped finite-column tower. -/
def holim : CochainComplex (D) ℤ :=
  CochainComplex.sequentialHomotopyLimit (tower Φ M)

/-- The isomorphism from the image of the negative-cyclic complex to the limit of its mapped columns. -/
def strictIso : F.obj M.complex ≅ limit (tower Φ M) :=
  F.mapIso (ColumnLimit.productLimitIso M) ≪≫
    CochainComplex.sequentialLimitCoefficientIso Φ A

/-- The comparison from the image complex to the homotopy limit of its mapped columns. -/
def comparison : F.obj M.complex ⟶ holim Φ M :=
  F.map (HomotopyCompletion.comparison M) ≫
    (CochainComplex.sequentialHomotopyLimitCoefficientIso Φ A).hom

/-- The completion comparison factors through the inverse limit of the mapped columns. -/
theorem comparison_eq_strict :
    comparison Φ M = (strictIso Φ M).hom ≫
      CochainComplex.sequentialLimitToHomotopyLimit (tower Φ M) := by
  simp only [comparison, HomotopyCompletion.comparison, F.map_comp, strictIso,
    Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [CochainComplex.sequentialLimitToHomotopyLimit_coefficient_isos]

/-- The completion comparison is a quasi-isomorphism. -/
instance comparison_quasiIso : QuasiIso (comparison Φ M) := by
  change QuasiIso (F.map (HomotopyCompletion.comparison M) ≫
    (CochainComplex.sequentialHomotopyLimitCoefficientIso Φ A).hom)
  infer_instance

/-- The homology isomorphism induced by the completion comparison. -/
def homologyIso (n : ℤ) :
    (F.obj M.complex).homology n ≅ (holim Φ M).homology n :=
  asIso (homologyMap (comparison Φ M) n)

/-- Each finite-column projection is the first cone component of the completion comparison. -/
@[reassoc]
theorem comparison_first_projection (n : ℤ) (k : ℕ) :
    (comparison Φ M).f n ≫ CochainComplex.sequentialHomotopyLimitFirst (tower Φ M) n ≫
        (Pi.π (fun k : ℕ => (tower Φ M).obj (op k)) k).f n =
      Φ.map ((FiniteColumns.projection M k).f n) := by
  have hp := congrArg (fun g => g.f n)
    (piComparison_π F (fun k : ℕ => A.obj (op k)) k)
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] at hp
  have hs := congrArg Φ.map (HomotopyCompletion.comparison_first_projection M n k)
  simp only [comparison, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    Category.assoc, CochainComplex.sequentialHomotopyLimitCoefficientIso_hom]
  rw [CochainComplex.sequentialHomotopyLimitCoefficientMap_first_assoc, hp]
  simpa only [Φ.map_comp, Category.assoc] using hs

/-- The second cone component of the completion comparison is zero. -/
@[reassoc]
theorem comparison_second (n : ℤ) :
    (comparison Φ M).f n ≫ CochainComplex.sequentialHomotopyLimitSecond (tower Φ M) n = 0 := by
  simp only [comparison, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    Category.assoc, CochainComplex.sequentialHomotopyLimitCoefficientIso_hom]
  rw [CochainComplex.sequentialHomotopyLimitCoefficientMap_second, ← Category.assoc,
    ← Φ.map_comp, HomotopyCompletion.comparison_second, Φ.map_zero, zero_comp]

/-- The sequential difference of the mapped finite-column tower is an epimorphism. -/
theorem difference_epi : Epi (sequentialDifference (tower Φ M)) :=
  HomologicalComplex.SequentialMilnorCoefficients.difference_epi Φ A
    (ColumnDifference.difference_epi M)

/-- The coefficient image of the negative-cyclic Milnor sequence is isomorphic
to the Milnor sequence of the mapped finite columns. -/
def milnorIso (n : ℤ) :
    (CompletionMilnor.sequence M n).map Φ ≅
      sequentialMilnorShortComplex (tower Φ M) (difference_epi Φ M) (n - 1) n (by omega) :=
  Φ.mapShortComplex.mapIso (CompletionMilnor.sequenceIso M n) ≪≫
    HomologicalComplex.SequentialMilnorCoefficients.milnorIso Φ A
      (ColumnDifference.difference_epi M) n

/-- The middle component of the Milnor isomorphism is induced by strictIso on homology. -/
@[simp]
theorem milnorIso_middle (n : ℤ) :
    (milnorIso Φ M n).hom.τ₂ =
      ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).app M.complex).inv ≫
        homologyMap (strictIso Φ M).hom n := by
  simp only [milnorIso, Iso.trans_hom, Functor.mapIso_hom, ShortComplex.comp_τ₂,
    CompletionMilnor.sequenceIso, ShortComplex.isoMk_hom_τ₂,
    CompletionMilnor.productHomologyIso, homologyMapIso_hom,
    HomologicalComplex.SequentialMilnorCoefficients.milnorIso_hom,
    HomologicalComplex.SequentialMilnorCoefficients.milnorMap_middle,
    HomologicalComplex.SequentialMilnorCoefficients.limitHomologyMap, Category.assoc]
  rw [← Category.assoc,
    (HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).inv.naturality
      (ColumnLimit.productLimitIso M).hom, Category.assoc, ← homologyMap_comp]
  simp only [strictIso, Iso.trans_hom, Functor.mapIso_hom,
    CochainComplex.sequentialLimitCoefficientIso_hom]

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FunctorImageCompletion
