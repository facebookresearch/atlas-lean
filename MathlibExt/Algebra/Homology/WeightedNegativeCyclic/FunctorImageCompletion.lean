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
# Functor images of actual negative-cyclic completion

An exact additive functor preserving countable products and sequential
limits maps the already-given negative-cyclic complex and its original
finite-column tower. The native product/limit comparisons give its actual
map to the mapped-column holim and its Milnor endpoint comparisons.
No new mixed-model constructor or cyclic operator is introduced. Source
and target category universes remain independent.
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

/-- The native tower consists of coefficient change of the complete actual
finite-column family, with every original bonding map. -/
def tower : ℕᵒᵖ ⥤ CochainComplex (D) ℤ := A ⋙ F

/-- The target is the native shifted-cone holim of that actual mapped tower. -/
def holim : CochainComplex (D) ℤ :=
  CochainComplex.sequentialHomotopyLimit (tower Φ M)

/-- The original full negative product has its strict functor coefficient
comparison with the limit of the actual mapped columns. -/
def strictIso : F.obj M.complex ≅ limit (tower Φ M) :=
  F.mapIso (ColumnLimit.productLimitIso M) ≪≫
    CochainComplex.sequentialLimitCoefficientIso Φ A

/-- The actual coefficient comparison is native coefficient change of the
original completion map followed by the earned shifted-cone comparison. -/
def comparison : F.obj M.complex ⟶ holim Φ M :=
  F.map (HomotopyCompletion.comparison M) ≫
    (CochainComplex.sequentialHomotopyLimitCoefficientIso Φ A).hom

/-- The comparison is also the actual strict limit map followed by the
original native limit-to-holim map of the mapped tower. -/
theorem comparison_eq_strict :
    comparison Φ M = (strictIso Φ M).hom ≫
      CochainComplex.sequentialLimitToHomotopyLimit (tower Φ M) := by
  simp only [comparison, HomotopyCompletion.comparison, F.map_comp, strictIso,
    Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [CochainComplex.sequentialLimitToHomotopyLimit_coefficient_isos]

/-- Exact coefficient change and actual product preservation earn the
quasi-isomorphism, rather than an input comparison outcome. -/
instance comparison_quasiIso : QuasiIso (comparison Φ M) := by
  change QuasiIso (F.map (HomotopyCompletion.comparison M) ≫
    (CochainComplex.sequentialHomotopyLimitCoefficientIso Φ A).hom)
  infer_instance

/-- Native homology of the actual functor coefficient completion comparison. -/
def homologyIso (n : ℤ) :
    (F.obj M.complex).homology n ≅ (holim Φ M).homology n :=
  asIso (homologyMap (comparison Φ M) n)

/-- The native first cone coordinate retains every actual extended
finite-column projection, including arbitrarily late columns. -/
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

/-- The second native cone coordinate remains zero after coefficient change. -/
@[reassoc]
theorem comparison_second (n : ℤ) :
    (comparison Φ M).f n ≫ CochainComplex.sequentialHomotopyLimitSecond (tower Φ M) n = 0 := by
  simp only [comparison, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    Category.assoc, CochainComplex.sequentialHomotopyLimitCoefficientIso_hom]
  rw [CochainComplex.sequentialHomotopyLimitCoefficientMap_second, ← Category.assoc,
    ← Φ.map_comp, HomotopyCompletion.comparison_second, Φ.map_zero, zero_comp]

/-- The actual extended finite-column difference is epic, earned from
exactness and the canonical product comparison. -/
theorem difference_epi : Epi (sequentialDifference (tower Φ M)) :=
  HomologicalComplex.SequentialMilnorCoefficients.difference_epi Φ A
    (ColumnDifference.difference_epi M)

/-- Native coefficient change preserves the original negative-product
Milnor sequence and all three actual endpoint maps. -/
def milnorIso (n : ℤ) :
    (CompletionMilnor.sequence M n).map Φ ≅
      sequentialMilnorShortComplex (tower Φ M) (difference_epi Φ M) (n - 1) n (by omega) :=
  Φ.mapShortComplex.mapIso (CompletionMilnor.sequenceIso M n) ≪≫
    HomologicalComplex.SequentialMilnorCoefficients.milnorIso Φ A
      (ColumnDifference.difference_epi M) n

/-- The actual middle Milnor map is native homology of the strict
functor coefficient full-product comparison. -/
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
