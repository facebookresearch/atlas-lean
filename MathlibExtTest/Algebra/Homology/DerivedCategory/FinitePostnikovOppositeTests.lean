/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.OppositeEquivalence
public import MathlibExtTest.Algebra.Homology.DerivedCategory.FinitePostnikovReflectionTests
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Opposite full coefficient maps on a nonzero residue-four class

The integer-module class is represented by a map from the free
integer module. Reversing its reader, full coefficient map and representative
gives a corepresented arrow in the opposite category with residue readout two.
The opposite-unop full-map square restores the same class.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.FinitePostnikovOpposite

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open DerivedCategory.FinitePostnikov
open MathlibExtTest.FinitePostnikovInteger
open MathlibExtTest.FinitePostnikovFullCoefficient
open MathlibExtTest.FinitePostnikovReflection

local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
local instance : HasDerivedCategory.{1} D := HasDerivedCategory.standard D

/-- The opposite of the same finite Postnikov spectral sequence. -/
abbrev opSequence := (spectralSequence F A).op

/-- The full coefficient map reversed on every page. -/
def opFull (n : ℕ) : opSequence ⟶ opSequence := SpectralSequence.opMap (full n)

/-- The class is represented by the canonical linear map from
the free integer module sending one to that class. -/
def rawClass : ModuleCat.of ℤ ℤ ⟶ ((spectralSequence F A).page 2).X (0, 0) :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ pageClass)

/-- The representative sends the integer generator to the class. -/
theorem rawClass_one : rawClass.hom 1 = pageClass :=
  LinearMap.toSpanSingleton_apply_one ℤ _ pageClass

/-- The reversed reader, coefficient-two map and representative
form a corepresented arrow from the opposite residue object to the free module. -/
def opReadout : Opposite.op (F.obj M) ⟶ Opposite.op (ModuleCat.of ℤ ℤ) :=
  pageReader.op ≫ ((opFull 2).hom 2).f (0, 0) ≫ rawClass.op

/-- The opposite-category arrow has residue-two readout on one
after unop, using the same cycle class and detector. -/
theorem opReadout_two : opReadout.unop.hom 1 = (2 : R) := by
  change pageReader.hom ((((full 2).hom 2).f (0, 0)).hom (rawClass.hom 1)) = (2 : R)
  rw [rawClass_one]
  exact full_two_read

/-- The corepresented opposite-category arrow is nonzero because its
residue readout is two rather than zero. -/
theorem opReadout_ne_zero : opReadout ≠ 0 := by
  intro h
  have hx := opReadout_two
  rw [h, unop_zero, ModuleCat.hom_zero, LinearMap.zero_apply] at hx
  exact (by decide : (0 : R) ≠ 2) hx

/-- The opposite coefficient-two full map is noninvertible, as detected
by the opposite-complex equivalences on the pages. -/
theorem op_two_not_isIso : ¬ IsIso (opFull 2) := by
  intro h
  exact full_two_not_isIso ((SpectralSequence.isIso_opMap_iff (full 2)).mp h)

/-- The opposite-unop full map commutes with the original-sequence
round-trip comparison, without changing its successor-homology equation. -/
theorem original_roundtrip_square :
    SpectralSequence.unopMap (opFull 2) ≫
        (SpectralSequence.unopOpIso (spectralSequence F A)).hom =
      (SpectralSequence.unopOpIso (spectralSequence F A)).hom ≫ full 2 :=
  SpectralSequence.unopOpIso_naturality (full 2)

/-- The residue readout remains two after the full round trip
and its canonical page comparison. -/
theorem roundtrip_class_read :
    pageReader.hom
      ((((SpectralSequence.unopOpIso (spectralSequence F A)).hom.hom 2).f (0, 0)).hom
        ((((SpectralSequence.unopMap (opFull 2)).hom 2).f (0, 0)).hom pageClass)) = (2 : R) := by
  change pageReader.hom ((((full 2).hom 2).f (0, 0)).hom pageClass) = (2 : R)
  exact full_two_read

/-- The second-page displacement reverses to `(-2,1)`, so its
opposite differential has the reversed endpoint map. -/
theorem opposite_second_page_d (p q : ℤ) :
    (opSequence.page 2).d (p, q) (p - 2, q + 1) =
      (((spectralSequence F A).page 2).d (p - 2, q + 1) (p, q)).op := rfl

/-- The reversed shape admits precisely the second-page endpoints
used by the same opposite differential. -/
theorem opposite_second_page_rel (p q : ℤ) :
    ((ComplexShape.up' ((2 : ℤ), 1 - 2)).symm).Rel (p, q) (p - 2, q + 1) :=
  (SpectralSequence.opposite_cohomological_rel 2 p q (p - 2) (q + 1)).2
    ⟨rfl, by omega⟩

end MathlibExtTest.FinitePostnikovOpposite
