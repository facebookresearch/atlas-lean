/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FunctorImageCoefficientNaturality

/-!
# Actual Milnor maps on mapped-column homotopy completions

The original native Milnor sequence of the mapped finite columns is
transported through its earned limit-to-holim homology comparison.
Coefficient change of the original negative-cyclic holim sequence gives
the same sequence, with native homology of the actual holim coefficient
map as its middle component. Its two inverse-system endpoints are retained.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe uR uD vD

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FunctorImageMilnorCompletion

variable {R : Type uR} [CommRing R]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  (Φ : ModuleCat.{uR} R ⥤ D) [Φ.Additive]
  [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  [PreservesLimitsOfShape (Discrete ℕ) Φ] [PreservesLimitsOfShape ℕᵒᵖ Φ]
  {G : GradedMixed R} {p : ℤ} (M : NegativeCyclicModel G p)

local notation "F" => Φ.mapHomologicalComplex (.up ℤ)
local notation "A" => FunctorImageCompletion.tower Φ M

/-- Native homology of the actual mapped-column limit-to-holim map.
Its quasi-isomorphism is earned by the actual difference epimorphism. -/
def mappedHomologyIso (n : ℤ) : (limit A).homology n ≅
    (FunctorImageCompletion.holim Φ M).homology n := by
  letI := CochainComplex.sequentialLimitToHomotopyLimit_quasiIso A
    (FunctorImageCompletion.difference_epi Φ M)
  exact asIso (homologyMap (CochainComplex.sequentialLimitToHomotopyLimit A) n)

/-- The actual target holim Milnor sequence keeps both original inverse
system endpoints and the native transported injection and edge. -/
def sequence (n : ℤ) : ShortComplex D :=
  ShortComplex.mk
    (sequentialMilnorInjection A (FunctorImageCompletion.difference_epi Φ M)
      (n - 1) n (by omega) ≫ (mappedHomologyIso Φ M n).hom)
    ((mappedHomologyIso Φ M n).inv ≫
      sequentialMilnorEdge A (FunctorImageCompletion.difference_epi Φ M)
        (n - 1) n (by omega))
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc,
      sequentialMilnorInjection_comp_edge])

/-- The target sequence is transport of the existing native Milnor
sequence through the actual mapped-column completion homology map. -/
def transportIso (n : ℤ) :
    sequentialMilnorShortComplex A (FunctorImageCompletion.difference_epi Φ M)
      (n - 1) n (by omega) ≅ sequence Φ M n :=
  ShortComplex.isoMk (Iso.refl _) (mappedHomologyIso Φ M n) (Iso.refl _)
    (by simp [sequence]) (by simp [sequence])

/-- The actual target sequence inherits the original native Milnor exactness. -/
theorem sequence_shortExact (n : ℤ) : (sequence Φ M n).ShortExact :=
  ShortComplex.shortExact_of_iso (transportIso Φ M n).symm
    (sequentialMilnorShortComplex_shortExact A (FunctorImageCompletion.difference_epi Φ M)
      (n - 1) n (by omega))

/-- Native homology of the actual coefficient comparison of holims. -/
def middleMap (n : ℤ) :
    Φ.obj ((HomotopyCompletion.holim M).homology n) ⟶
      (FunctorImageCompletion.holim Φ M).homology n :=
  ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).app
    (HomotopyCompletion.holim M)).inv ≫
      homologyMap (CochainComplex.sequentialHomotopyLimitCoefficientMap Φ (ColumnTower.tower M)) n

/-- The original holim sequence and the native mapped-column sequence
have their earned coefficient comparison, without a sequence output input. -/
def sequenceIso (n : ℤ) :
    (CompletionMilnor.holimSequence M n).map Φ ≅ sequence Φ M n :=
  Φ.mapShortComplex.mapIso (CompletionMilnor.holimSequenceIso M n).symm ≪≫
    FunctorImageCompletion.milnorIso Φ M n ≪≫ transportIso Φ M n

/-- The full negative-product and mapped-column completion homology maps
retain the same actual coefficient comparison square. -/
@[reassoc]
theorem middleMap_square (n : ℤ) :
    Φ.map (HomotopyCompletion.homologyIso M n).hom ≫ middleMap Φ M n =
      ((FunctorImageCompletion.milnorIso Φ M n).hom.τ₂) ≫ (mappedHomologyIso Φ M n).hom := by
  simp only [middleMap, HomotopyCompletion.homologyIso, asIso_hom, Category.assoc]
  rw [← Category.assoc,
    (HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).inv.naturality
      (HomotopyCompletion.comparison M), Category.assoc, ← homologyMap_comp]
  rw [← CochainComplex.sequentialHomotopyLimitCoefficientIso_hom,
    ← FunctorImageCompletion.comparison, FunctorImageCompletion.comparison_eq_strict,
    homologyMap_comp, FunctorImageCompletion.milnorIso_middle]
  rfl

/-- The middle component is exactly native homology of the original
coefficient map of shifted-cone holims. -/
@[simp]
theorem sequenceIso_middle (n : ℤ) : (sequenceIso Φ M n).hom.τ₂ = middleMap Φ M n := by
  simp only [sequenceIso, Iso.trans_hom, Functor.mapIso_hom, ShortComplex.comp_τ₂,
    CompletionMilnor.holimSequenceIso, ShortComplex.isoMk_inv_τ₂,
    transportIso, ShortComplex.isoMk_hom_τ₂]
  apply (cancel_epi (Φ.map (HomotopyCompletion.homologyIso M n).hom)).1
  rw [← Category.assoc, ← Φ.map_comp, Iso.hom_inv_id, Φ.map_id,
    Category.id_comp, middleMap_square]

/-- The preceding inverse-system endpoint keeps the original canonical
lim¹ coefficient map through the mapped-column holim transport. -/
@[simp]
theorem sequenceIso_first (n : ℤ) :
    (sequenceIso Φ M n).hom.τ₁ =
      HomologicalComplex.SequentialMilnorCoefficients.leftMap Φ (ColumnTower.tower M) n := by
  simp only [sequenceIso, Iso.trans_hom, Functor.mapIso_hom, ShortComplex.comp_τ₁,
    CompletionMilnor.holimSequenceIso, ShortComplex.isoMk_inv_τ₁,
    FunctorImageCompletion.milnorIso, CompletionMilnor.sequenceIso,
    ShortComplex.isoMk_hom_τ₁, Iso.refl_hom, Φ.map_id, Category.id_comp, Category.comp_id,
    HomologicalComplex.SequentialMilnorCoefficients.milnorIso_hom,
    HomologicalComplex.SequentialMilnorCoefficients.milnorMap_first,
    transportIso, ShortComplex.isoMk_hom_τ₁]

/-- The current inverse-system endpoint keeps the native limit-post
coefficient map and the original homology-tower comparison. -/
@[simp]
theorem sequenceIso_last (n : ℤ) :
    (sequenceIso Φ M n).hom.τ₃ =
      HomologicalComplex.SequentialMilnorCoefficients.rightMap Φ (ColumnTower.tower M) n := by
  simp only [sequenceIso, Iso.trans_hom, Functor.mapIso_hom, ShortComplex.comp_τ₃,
    CompletionMilnor.holimSequenceIso, ShortComplex.isoMk_inv_τ₃,
    FunctorImageCompletion.milnorIso, CompletionMilnor.sequenceIso,
    ShortComplex.isoMk_hom_τ₃, Iso.refl_hom, Φ.map_id, Category.id_comp, Category.comp_id,
    HomologicalComplex.SequentialMilnorCoefficients.milnorIso_hom,
    HomologicalComplex.SequentialMilnorCoefficients.milnorMap_last,
    transportIso, ShortComplex.isoMk_hom_τ₃]

/-- The original negative-cyclic holim connecting map preserves the
actual mapped-column injection and the canonical preceding lim¹ map. -/
@[reassoc]
theorem injection_square (n : ℤ) :
    HomologicalComplex.SequentialMilnorCoefficients.leftMap Φ (ColumnTower.tower M) n ≫
        (sequence Φ M n).f =
      Φ.map (CompletionMilnor.holimInjection M n) ≫ middleMap Φ M n := by
  have h := (sequenceIso Φ M n).hom.comm₁₂
  simpa only [sequenceIso_first, sequenceIso_middle, CompletionMilnor.holimSequence] using h

/-- The actual holim finite-homology edge preserves the original native
coefficient comparison on the current inverse limit. -/
@[reassoc]
theorem edge_square (n : ℤ) :
    middleMap Φ M n ≫ (sequence Φ M n).g =
      Φ.map (CompletionMilnor.holimEdge M n) ≫
        HomologicalComplex.SequentialMilnorCoefficients.rightMap Φ (ColumnTower.tower M) n := by
  have h := (sequenceIso Φ M n).hom.comm₂₃
  simpa only [sequenceIso_middle, sequenceIso_last, CompletionMilnor.holimSequence] using h

/-- Each actual finite projection of the mapped-column holim edge is the
original mapped tower homology projection through its earned completion. -/
@[reassoc]
theorem edge_projection (n : ℤ) (k : ℕ) :
    (sequence Φ M n).g ≫ limit.π (sequentialHomologyTower A n) (op k) =
      (mappedHomologyIso Φ M n).inv ≫ homologyMap (limit.π A (op k)) n := by
  simp only [sequence, Category.assoc]
  rw [sequentialMilnorEdge_π]

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FunctorImageMilnorCompletion
