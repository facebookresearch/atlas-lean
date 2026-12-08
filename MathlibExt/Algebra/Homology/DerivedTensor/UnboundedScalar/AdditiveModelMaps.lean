/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.UnboundedScalar.SourceAugmentation

/-!
# Additivity of actual arbitrary-unbounded model lifts

Native derived-Hom bijectivity forces the unique source lift to preserve zero, sums and
negatives. Thus the actual replacement functor into the homotopy category is additive;
applying any additive coefficient functor gives additive model maps. These are earned
from the source-augmentation characterization, not supplied linearity or output laws.

All complexes may be unbounded. The existence of a source model at every input remains
an explicit prerequisite of a source family and is not asserted by these map laws.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u uD vD

namespace ModuleCat.DerivedTensor.UnboundedScalar

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]

/-- Native source homotopy lifts preserve zero by their actual derived augmentation characterization. -/
theorem SourceModel.derivedLift_zero {X Y : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) (q : SourceModel Y) : p.derivedLift q 0 = 0 := by
  apply (CochainComplex.IsKProjective.Qh_map_bijective p.complex _).injective
  rw [SourceModel.derivedLift_readback, Functor.map_zero]
  simp only [SourceModel.derivedComparison, Limits.comp_zero, Limits.zero_comp]

/-- Native source homotopy lifts preserve sums, rather than requiring a chosen additive lift law. -/
theorem SourceModel.derivedLift_add {X Y : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) (q : SourceModel Y)
    (h k : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y) :
    p.derivedLift q (h + k) = p.derivedLift q h + p.derivedLift q k := by
  apply (CochainComplex.IsKProjective.Qh_map_bijective p.complex _).injective
  rw [Functor.map_add, SourceModel.derivedLift_readback,
    SourceModel.derivedLift_readback, SourceModel.derivedLift_readback]
  simp only [SourceModel.derivedComparison, Preadditive.comp_add, Preadditive.add_comp]

/-- Negatives are preserved by the actual unique source lift. -/
theorem SourceModel.derivedLift_neg {X Y : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) (q : SourceModel Y)
    (h : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y) :
    p.derivedLift q (-h) = -p.derivedLift q h := by
  apply (CochainComplex.IsKProjective.Qh_map_bijective p.complex _).injective
  rw [Functor.map_neg, SourceModel.derivedLift_readback, SourceModel.derivedLift_readback]
  simp only [SourceModel.derivedComparison, Preadditive.comp_neg, Preadditive.neg_comp]

instance sourceReplacementFunctor_additive (P : SourceModelFamily (R := R)) :
    (sourceReplacementFunctor P).Additive where
  map_add f g := by
    change (P _).derivedLift (P _) (DerivedCategory.Q.map (f + g)) =
      (P _).derivedLift (P _) (DerivedCategory.Q.map f) +
        (P _).derivedLift (P _) (DerivedCategory.Q.map g)
    rw [Functor.map_add, SourceModel.derivedLift_add]

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory D]
  (F : ModuleCat.{u} R ⥤ D) [F.Additive]

instance modelHomotopyValue_additive : (modelHomotopyValue F).Additive :=
  inferInstanceAs (F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).Additive

instance sourceModelValue_additive (P : SourceModelFamily (R := R)) :
    (sourceModelValue F P).Additive :=
  inferInstanceAs (sourceReplacementFunctor P ⋙ modelHomotopyValue F).Additive

/-- Zero derived input maps give zero actual coefficient-model maps. -/
theorem sourceModelMappedMap_zero {X Y : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) (q : SourceModel Y) : sourceModelMappedMap F p q 0 = 0 := by
  simp only [sourceModelMappedMap, SourceModel.derivedLift_zero, Functor.map_zero,
    Limits.comp_zero, Limits.zero_comp]

/-- Actual coefficient-model maps preserve derived input sums. -/
theorem sourceModelMappedMap_add {X Y : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) (q : SourceModel Y)
    (h k : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y) :
    sourceModelMappedMap F p q (h + k) = sourceModelMappedMap F p q h + sourceModelMappedMap F p q k := by
  simp only [sourceModelMappedMap, SourceModel.derivedLift_add, Functor.map_add,
    Preadditive.comp_add, Preadditive.add_comp]

end ModuleCat.DerivedTensor.UnboundedScalar
