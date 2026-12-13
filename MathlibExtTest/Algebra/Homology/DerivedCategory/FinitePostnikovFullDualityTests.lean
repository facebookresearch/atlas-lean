/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.UnopSuccessor
public import MathlibExtTest.Algebra.Homology.DerivedCategory.FinitePostnikovSpectralObjectOppositeTests

/-!
# Full opposite comparison on the original coefficient-two class

The full spectral-sequence comparison intertwines the coefficient-two map
of the reversed spectral object with the opposite original full map. Its
forward and inverse second-page components retain the original class chart,
so the corepresented integer-generator readout remains nonzero and equals two.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.FinitePostnikovFullDuality

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open DerivedCategory.FinitePostnikov
open MathlibExtTest.FinitePostnikovInteger
open MathlibExtTest.FinitePostnikovFullCoefficient
open MathlibExtTest.FinitePostnikovOpposite
open MathlibExtTest.FinitePostnikovSpectralObjectOpposite

local instance source_derivedCategory : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
local instance target_derivedCategory : HasDerivedCategory.{1} D := HasDerivedCategory.standard D

/-- The full comparison uses the same original cohomological spectral
object, opposite recipe and residue-four class chart. -/
abbrev fullIso := CategoryTheory.Abelian.SpectralObject.opSpectralSequenceIso data I

/-- The actual full coefficient-two maps commute with the full comparison. -/
theorem full_two_square : nativeFull 2 ≫ fullIso.hom = fullIso.hom ≫ opFull 2 := by
  have h := CategoryTheory.Abelian.SpectralObject.opSpectralSequenceIso_naturality
    data I (phi 2)
  rw [original_full] at h
  exact h

/-- The full comparison evaluated at the original second-page position
is the same original page-object chart. -/
theorem full_page_iso : HomologicalComplex.Hom.isoApp
    ((CategoryTheory.SpectralSequence.pageFunctor Dᵒᵖ _ 2 2 (le_refl _)).mapIso fullIso)
      (0, 0) = pageIso := by
  apply Iso.ext
  exact CategoryTheory.Abelian.SpectralObject.opSpectralSequenceIso_hom_f
    data I 2 (le_refl _) (0, 0)

/-- The inverse full comparison retains the original inverse class chart. -/
theorem full_inverse_f : (fullIso.inv.hom 2).f (0, 0) = pageIso.inv :=
  congrArg Iso.inv full_page_iso

/-- The original reader and integer representative applied through the
forward and inverse full comparison give the same corepresented arrow. -/
def fullReadout : Opposite.op (F.obj M) ⟶ Opposite.op (ModuleCat.of ℤ ℤ) :=
  pageReader.op ≫ (fullIso.inv.hom 2).f (0, 0) ≫ ((nativeFull 2).hom 2).f (0, 0) ≫
    (fullIso.hom.hom 2).f (0, 0) ≫ rawClass.op

/-- The full comparison retains the actual reversed-object readout arrow. -/
theorem fullReadout_eq : fullReadout = nativeOpReadout := by
  simp only [fullReadout, full_inverse_f, fullIso,
    CategoryTheory.Abelian.SpectralObject.opSpectralSequenceIso_hom_f,
    nativeOpReadout, pageIso]

/-- The full-comparison arrow sends the original integer generator to two. -/
theorem fullReadout_two : fullReadout.unop.hom 1 = (2 : R) := by
  rw [fullReadout_eq]
  exact nativeOpReadout_two

/-- The full-comparison readout is nonzero on the same original class. -/
theorem fullReadout_ne_zero : fullReadout ≠ 0 := by
  rw [fullReadout_eq]
  exact nativeOpReadout_ne_zero

/-- The full comparison retains the actual second-to-third-page
successor-homology square on every original object index. -/
theorem full_two_successor (pq : ℤ × ℤ) :
    HomologicalComplex.homologyMap (fullIso.hom.hom 2) pq ≫ (opSequence.iso 2 3 pq).hom =
      (nativeOpSequence.iso 2 3 pq).hom ≫ (fullIso.hom.hom 3).f pq :=
  fullIso.hom.comm 2 3 pq

end MathlibExtTest.FinitePostnikovFullDuality
