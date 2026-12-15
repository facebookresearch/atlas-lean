/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologySequence.ComparisonKernelCoefficientNaturality
public import MathlibExtTest.Algebra.Homology.HomologySequence.ComparisonKernelNonzero

/-!
# Nonzero integer coefficient transformations

The original two-term comparison has a kernel class whose connecting reader
is one. Coefficient transformations with components twice and three times
the identity act on its transported class with readouts two and three.
Their actual composite has readout six. The class and connecting reader
come from the original comparison, before the coefficient maps are applied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.HomologySequence.ComparisonKernel
open HomologicalComplex.HomologySequence.ComparisonKernel.FunctorTransport
open MathlibExtTest.HomologySequence.ComparisonKernelFixture
open MathlibExtTest.HomologySequence.ComparisonKernelNonzero

namespace MathlibExtTest.HomologySequence.ComparisonKernelCoefficient

def coefficientTwo : 𝟭 C ⟶ 𝟭 C where
  app X := 𝟙 X + 𝟙 X
  naturality {X Y} f := by
    simp only [Functor.id_map, comp_add, add_comp, Category.comp_id, Category.id_comp]

def coefficientThree : 𝟭 C ⟶ 𝟭 C where
  app X := (𝟙 X + 𝟙 X) + 𝟙 X
  naturality {X Y} f := by
    simp only [Functor.id_map, comp_add, add_comp, Category.comp_id, Category.id_comp]

abbrev mappedComparison := ((𝟭 C).mapHomologicalComplex shape).mapShortComplex.map comparison
abbrev mappedKernel := extraKernel mappedComparison 1

def mappedUnitMap : integral ⟶ mappedKernel :=
  unitMap ≫ (extraKernelIso (𝟭 C) comparison 1).hom

def mappedUnit : mappedKernel := mappedUnitMap.hom 1

def mappedReader : mappedKernel ⟶ integral :=
  (extraKernelIso (𝟭 C) comparison 1).inv ≫ reader

@[reassoc]
lemma mappedUnitMap_reader : mappedUnitMap ≫ mappedReader = 𝟙 integral := by
  simp only [mappedUnitMap, mappedReader, Category.assoc, Iso.hom_inv_id_assoc,
    unitMap_reader]

theorem mappedUnit_read : mappedReader.hom mappedUnit = 1 := by
  change (mappedUnitMap ≫ mappedReader).hom 1 = 1
  rw [mappedUnitMap_reader]
  rfl

theorem mappedUnit_ne_zero : mappedUnit ≠ 0 := by
  intro h
  have hr := mappedUnit_read
  rw [h, map_zero] at hr
  norm_num at hr

def twoMap : mappedKernel ⟶ mappedKernel :=
  extraKernelCoefficientMap coefficientTwo comparison 1

def threeMap : mappedKernel ⟶ mappedKernel :=
  extraKernelCoefficientMap coefficientThree comparison 1

def compositeMap : mappedKernel ⟶ mappedKernel := twoMap ≫ threeMap

/-- Coefficient naturality preserves the original connecting readout. -/
@[reassoc]
lemma coefficient_reader (α : 𝟭 C ⟶ 𝟭 C) :
    extraKernelCoefficientMap α comparison 1 ≫ mappedReader =
      mappedReader ≫ α.app integral := by
  apply (cancel_epi (extraKernelIso (𝟭 C) comparison 1).hom).1
  simp only [mappedReader, Category.assoc, ← extraKernelIso_coefficient_assoc,
    Iso.hom_inv_id_assoc]
  exact (α.naturality reader).symm

theorem twoMap_unit_read : mappedReader.hom (twoMap.hom mappedUnit) = 2 := by
  change (mappedUnitMap ≫ twoMap ≫ mappedReader).hom 1 = 2
  rw [twoMap, coefficient_reader, ← Category.assoc, mappedUnitMap_reader,
    Category.id_comp]
  rfl

theorem twoMap_ne_identity : twoMap ≠ 𝟙 mappedKernel := by
  intro h
  have hr := twoMap_unit_read
  rw [h] at hr
  change mappedReader.hom mappedUnit = 2 at hr
  rw [mappedUnit_read] at hr
  norm_num at hr

theorem threeMap_unit_read : mappedReader.hom (threeMap.hom mappedUnit) = 3 := by
  change (mappedUnitMap ≫ threeMap ≫ mappedReader).hom 1 = 3
  rw [threeMap, coefficient_reader, ← Category.assoc, mappedUnitMap_reader,
    Category.id_comp]
  rfl

theorem compositeMap_coefficient :
    extraKernelCoefficientMap (coefficientTwo ≫ coefficientThree) comparison 1 =
      compositeMap :=
  extraKernelCoefficientMap_comp coefficientTwo coefficientThree comparison 1

theorem compositeMap_unit_read : mappedReader.hom (compositeMap.hom mappedUnit) = 6 := by
  change (mappedUnitMap ≫ compositeMap ≫ mappedReader).hom 1 = 6
  simp only [compositeMap, twoMap, threeMap, Category.assoc, coefficient_reader,
    coefficient_reader_assoc, mappedUnitMap_reader_assoc, Category.id_comp]
  rfl

theorem compositeMap_ne_zero : compositeMap ≠ 0 := by
  intro h
  have hr := compositeMap_unit_read
  rw [h] at hr
  change mappedReader.hom 0 = 6 at hr
  rw [map_zero] at hr
  norm_num at hr

theorem compositeMap_ne_twoMap : compositeMap ≠ twoMap := by
  intro h
  have hr := compositeMap_unit_read
  rw [h, twoMap_unit_read] at hr
  norm_num at hr

end MathlibExtTest.HomologySequence.ComparisonKernelCoefficient
