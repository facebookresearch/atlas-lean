/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.MapFunctorCoherence
public import MathlibExtTest.Algebra.Homology.DerivedCategory.FinitePostnikovForgetTargetTests

/-!
# Target-composition comparison on a nonzero residue-four class

Integer forgetting followed by the identity additive-group functor retains
the full coefficient-two map and its nonzero residue readout. The canonical
composition and identity comparisons commute with that same full map.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.FinitePostnikovTargetComposition

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open DerivedCategory.FinitePostnikov
open MathlibExtTest.FinitePostnikovInteger
open MathlibExtTest.FinitePostnikovFullCoefficient
open MathlibExtTest.FinitePostnikovForgetTarget

local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
local instance : HasDerivedCategory.{1} D := HasDerivedCategory.standard D
local instance : T.Additive := inferInstance
local instance : T.PreservesHomology :=
  ((Functor.exact_tfae T).out 4 3).mp ⟨inferInstance, inferInstance⟩
local instance : (T ⋙ 𝟭 AddCommGrpCat.{0}).PreservesHomology :=
  Functor.preservesHomology_comp T (𝟭 _)

/-- The comparison between two successive target applications and their
composite is the full-sequence comparison on the finite Postnikov sequence. -/
abbrev compositionIso :=
  Functor.mapSpectralSequenceCompIso T (𝟭 AddCommGrpCat.{0}) (spectralSequence F A)

/-- The same coefficient-two full morphism commutes with target composition. -/
theorem coefficient_two_composition_square :
    (𝟭 AddCommGrpCat.{0}).mapSpectralSequenceHom (mappedFull 2) ≫ compositionIso.hom =
      compositionIso.hom ≫ (T ⋙ 𝟭 AddCommGrpCat.{0}).mapSpectralSequenceHom (full 2) :=
  Functor.mapSpectralSequenceCompIso_naturality T (𝟭 AddCommGrpCat.{0}) (full 2)

/-- The identity target comparison commutes with the forgotten full coefficient map. -/
theorem coefficient_two_identity_square :
    (𝟭 AddCommGrpCat.{0}).mapSpectralSequenceHom (mappedFull 2) ≫
        (Functor.mapSpectralSequenceIdIso mappedSequence).hom =
      (Functor.mapSpectralSequenceIdIso mappedSequence).hom ≫ mappedFull 2 :=
  Functor.mapSpectralSequenceIdIso_naturality (mappedFull 2)

/-- The class retains its residue-two readout after the full
coefficient map and the canonical target-composition comparison. -/
theorem composition_class_read :
    (T.map pageReader).hom
      (((compositionIso.hom.hom 2).f (0, 0)).hom
        (((((𝟭 AddCommGrpCat.{0}).mapSpectralSequenceHom (mappedFull 2)).hom 2).f
          (0, 0)).hom sourceClass)) = (2 : R) := by
  change pageReader.hom ((((full 2).hom 2).f (0, 0)).hom pageClass) = (2 : R)
  exact full_two_read

/-- The class transported through target composition is nonzero, as its
residue-two readout is nonzero. -/
theorem composition_class_ne_zero :
    ((compositionIso.hom.hom 2).f (0, 0)).hom
      (((((𝟭 AddCommGrpCat.{0}).mapSpectralSequenceHom (mappedFull 2)).hom 2).f
        (0, 0)).hom sourceClass) ≠ 0 := by
  intro h
  have hx := composition_class_read
  rw [h, map_zero] at hx
  exact (by decide : (0 : R) ≠ 2) hx

end MathlibExtTest.FinitePostnikovTargetComposition
