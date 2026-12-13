/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.OppositeSpectralSequenceChart
public import MathlibExtTest.Algebra.Homology.DerivedCategory.FinitePostnikovOppositeTests

/-!
# Original residue classes after spectral-object reversal

The opposite cohomological spectral object carries the coefficient-two
map on its reversed sequence. The canonical page-object comparison
intertwines it with the opposite full map. The corepresented
integer-module arrow retains its nonzero residue-two readout through that chart.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.FinitePostnikovSpectralObjectOpposite

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open DerivedCategory.FinitePostnikov
open MathlibExtTest.FinitePostnikovInteger
open MathlibExtTest.FinitePostnikovFullCoefficient
open MathlibExtTest.FinitePostnikovOpposite

local instance source_derivedCategory : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
local instance target_derivedCategory : HasDerivedCategory.{1} D := HasDerivedCategory.standard D

abbrev data := CategoryTheory.Abelian.SpectralObject.coreE₂CohomologicalInt

/-- The cohomological coefficient transformation on the same
chosen input, before reversing its spectral object. -/
abbrev phi (n : ℕ) := cohomologyCoefficientMap (coefficient n) A

/-- The sequence of the reversed spectral object,
with its reversed recipe and support conditions. -/
abbrev nativeOpSequence := I.op.spectralSequence data.op

/-- The coefficient map on the reversed spectral object
gives a full map of its same reversed sequence. -/
def nativeFull (n : ℕ) : nativeOpSequence ⟶ nativeOpSequence :=
  (CategoryTheory.Abelian.SpectralObject.opMap (phi n)).spectralSequenceMap data.op

/-- The canonical page-object comparison uses the opposite
defining short complex at the `(0,0)` second-page position. -/
abbrev pageIso :=
  CategoryTheory.Abelian.SpectralObject.opSpectralSequencePageXIso data I 2 (le_refl _) (0, 0)

/-- The spectral-object sequence map is the same already
constructed full coefficient map on every page. -/
theorem original_full (n : ℕ) : (phi n).spectralSequenceMap data = full n := by
  apply CategoryTheory.SpectralSequence.hom_ext
  intro r hr
  exact (coefficientSpectralSequenceMap_hom (coefficient n) A r hr).symm

/-- The reversed coefficient-two page map commutes with the
canonical chart and the opposite full coefficient map. -/
theorem native_two_page_square :
    ((nativeFull 2).hom 2).f (0, 0) ≫ pageIso.hom =
      pageIso.hom ≫ ((opFull 2).hom 2).f (0, 0) := by
  have h := CategoryTheory.Abelian.SpectralObject.opSpectralSequencePageXIso_naturality
    data (phi 2) 2 (le_refl _) (0, 0)
  rw [original_full] at h
  exact h

/-- The reversed reader and free-integer representative are
applied through the opposite-object chart and coefficient-two map. -/
def nativeOpReadout : Opposite.op (F.obj M) ⟶ Opposite.op (ModuleCat.of ℤ ℤ) :=
  pageReader.op ≫ pageIso.inv ≫ ((nativeFull 2).hom 2).f (0, 0) ≫
    pageIso.hom ≫ rawClass.op

/-- The reversed spectral-object readout is the same physical
corepresented arrow as the full-sequence opposite readout. -/
theorem nativeOpReadout_eq : nativeOpReadout = opReadout := by
  change pageReader.op ≫ pageIso.inv ≫ ((nativeFull 2).hom 2).f (0, 0) ≫
      pageIso.hom ≫ rawClass.op =
    pageReader.op ≫ ((opFull 2).hom 2).f (0, 0) ≫ rawClass.op
  rw [reassoc_of% native_two_page_square, Iso.inv_hom_id_assoc]

/-- The reversed spectral-object map retains the original
residue-two readout on the free integer generator. -/
theorem nativeOpReadout_two : nativeOpReadout.unop.hom 1 = (2 : R) := by
  rw [nativeOpReadout_eq]
  exact opReadout_two

/-- The opposite-spectral-object readout is nonzero. -/
theorem nativeOpReadout_ne_zero : nativeOpReadout ≠ 0 := by
  rw [nativeOpReadout_eq]
  exact opReadout_ne_zero

/-- The full reversed map retains the second-to-third-page
successor-homology compatibility, with the same recipe and object indices. -/
theorem native_two_successor (pq : ℤ × ℤ) :
    HomologicalComplex.homologyMap ((nativeFull 2).hom 2) pq ≫
        (nativeOpSequence.iso 2 3 pq).hom =
      (nativeOpSequence.iso 2 3 pq).hom ≫ ((nativeFull 2).hom 3).f pq :=
  (nativeFull 2).comm 2 3 pq

end MathlibExtTest.FinitePostnikovSpectralObjectOpposite
