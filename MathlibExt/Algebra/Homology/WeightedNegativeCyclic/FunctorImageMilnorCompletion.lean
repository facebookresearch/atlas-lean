/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FunctorImageCoefficientNaturality

/-!
# Milnor sequences for mapped-column homotopy limits

The inverse limit of the mapped finite columns has the same homology
as their sequential homotopy limit. Transporting the Milnor sequence
along this isomorphism gives a short exact sequence with middle term
H^n of the homotopy limit and endpoints lim¹ H^(n-1) and lim H^n.

The coefficient image of the negative-cyclic homotopy-limit sequence
is isomorphic to this sequence, with the middle map induced on homology
by the homotopy-limit coefficient comparison.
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

/-- The limit-to-homotopy-limit map induces a homology isomorphism for the mapped columns. -/
def mappedHomologyIso (n : ℤ) : (limit A).homology n ≅
    (FunctorImageCompletion.holim Φ M).homology n := by
  letI := CochainComplex.sequentialLimitToHomotopyLimit_quasiIso A
    (FunctorImageCompletion.difference_epi Φ M)
  exact asIso (homologyMap (CochainComplex.sequentialLimitToHomotopyLimit A) n)

/-- The Milnor sequence with the homology of the mapped-column homotopy limit as its middle term. -/
def sequence (n : ℤ) : ShortComplex D :=
  ShortComplex.mk
    (sequentialMilnorInjection A (FunctorImageCompletion.difference_epi Φ M)
      (n - 1) n (by omega) ≫ (mappedHomologyIso Φ M n).hom)
    ((mappedHomologyIso Φ M n).inv ≫
      sequentialMilnorEdge A (FunctorImageCompletion.difference_epi Φ M)
        (n - 1) n (by omega))
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc,
      sequentialMilnorInjection_comp_edge])

/-- The Milnor sequence isomorphism induced by the limit-to-homotopy-limit homology isomorphism. -/
def transportIso (n : ℤ) :
    sequentialMilnorShortComplex A (FunctorImageCompletion.difference_epi Φ M)
      (n - 1) n (by omega) ≅ sequence Φ M n :=
  ShortComplex.isoMk (Iso.refl _) (mappedHomologyIso Φ M n) (Iso.refl _)
    (by simp [sequence]) (by simp [sequence])

/-- The Milnor sequence of the mapped-column homotopy limit is short exact. -/
theorem sequence_shortExact (n : ℤ) : (sequence Φ M n).ShortExact :=
  ShortComplex.shortExact_of_iso (transportIso Φ M n).symm
    (sequentialMilnorShortComplex_shortExact A (FunctorImageCompletion.difference_epi Φ M)
      (n - 1) n (by omega))

/-- The map on homology induced by the homotopy-limit coefficient comparison. -/
def middleMap (n : ℤ) :
    Φ.obj ((HomotopyCompletion.holim M).homology n) ⟶
      (FunctorImageCompletion.holim Φ M).homology n :=
  ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).app
    (HomotopyCompletion.holim M)).inv ≫
      homologyMap (CochainComplex.sequentialHomotopyLimitCoefficientMap Φ (ColumnTower.tower M)) n

/-- The coefficient image of the negative-cyclic homotopy-limit Milnor sequence
is isomorphic to the Milnor sequence of the mapped columns. -/
def sequenceIso (n : ℤ) :
    (CompletionMilnor.holimSequence M n).map Φ ≅ sequence Φ M n :=
  Φ.mapShortComplex.mapIso (CompletionMilnor.holimSequenceIso M n).symm ≪≫
    FunctorImageCompletion.milnorIso Φ M n ≪≫ transportIso Φ M n

/-- The full-complex and homotopy-limit homology comparisons commute with coefficient change. -/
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

/-- The middle component of sequenceIso is the map induced by the holim coefficient comparison. -/
@[simp]
theorem sequenceIso_middle (n : ℤ) : (sequenceIso Φ M n).hom.τ₂ = middleMap Φ M n := by
  simp only [sequenceIso, Iso.trans_hom, Functor.mapIso_hom, ShortComplex.comp_τ₂,
    CompletionMilnor.holimSequenceIso, ShortComplex.isoMk_inv_τ₂,
    transportIso, ShortComplex.isoMk_hom_τ₂]
  apply (cancel_epi (Φ.map (HomotopyCompletion.homologyIso M n).hom)).1
  rw [← Category.assoc, ← Φ.map_comp, Iso.hom_inv_id, Φ.map_id,
    Category.id_comp, middleMap_square]

/-- The first component of sequenceIso is the coefficient comparison on lim¹. -/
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

/-- The last component of sequenceIso is the coefficient comparison on the inverse limit of homology. -/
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

/-- The lim¹ injection commutes with the coefficient comparison on homotopy-limit homology. -/
@[reassoc]
theorem injection_square (n : ℤ) :
    HomologicalComplex.SequentialMilnorCoefficients.leftMap Φ (ColumnTower.tower M) n ≫
        (sequence Φ M n).f =
      Φ.map (CompletionMilnor.holimInjection M n) ≫ middleMap Φ M n := by
  have h := (sequenceIso Φ M n).hom.comm₁₂
  simpa only [sequenceIso_first, sequenceIso_middle, CompletionMilnor.holimSequence] using h

/-- The Milnor edge map commutes with the coefficient comparison on the inverse limit of homology. -/
@[reassoc]
theorem edge_square (n : ℤ) :
    middleMap Φ M n ≫ (sequence Φ M n).g =
      Φ.map (CompletionMilnor.holimEdge M n) ≫
        HomologicalComplex.SequentialMilnorCoefficients.rightMap Φ (ColumnTower.tower M) n := by
  have h := (sequenceIso Φ M n).hom.comm₂₃
  simpa only [sequenceIso_middle, sequenceIso_last, CompletionMilnor.holimSequence] using h

/-- Projecting the Milnor edge map to a finite column agrees with its homology projection. -/
@[reassoc]
theorem edge_projection (n : ℤ) (k : ℕ) :
    (sequence Φ M n).g ≫ limit.π (sequentialHomologyTower A n) (op k) =
      (mappedHomologyIso Φ M n).inv ≫ homologyMap (limit.π A (op k)) n := by
  simp only [sequence, Category.assoc]
  rw [sequentialMilnorEdge_π]

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FunctorImageMilnorCompletion
