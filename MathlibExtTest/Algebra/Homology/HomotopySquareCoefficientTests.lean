/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExtTest.Algebra.Homology.HomotopySquareIntegerDiskTests
public import Mathlib.Algebra.Category.Grp.Basic
public meta import Mathlib.Tactic.Ext
public meta import Mathlib.Tactic.NormNum

/-!
# Coefficient transport of the nonzero integer disk square

The additive forgetful functor carries the preformed integer generator, the
chosen negative disk homotopy and the independent reader to additive groups.
The actual native cone comparison gives the same nonzero coordinate value.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open MathlibExtTest.IntegerHomotopySquare

namespace MathlibExtTest.IntegerSquareCoefficients

abbrev A := AddCommGrpCat.{0}
abbrev coefficientFunctor : C ⥤ A := forget₂ C A
abbrev Z' : A := coefficientFunctor.obj Z
abbrev f' := (coefficientFunctor.mapHomologicalComplex shape).map f
abbrev ψ' := (coefficientFunctor.mapHomologicalComplex shape).map ψ
abbrev mappedSquare := HomologicalComplex.HomotopySquare.mapCoefficients coefficientFunctor diskSquare

abbrev sourceComparison := homotopyCofiber.mapHomologicalComplexObjIso f coefficientFunctor
abbrev targetComparison := homotopyCofiber.mapHomologicalComplexObjIso ψ coefficientFunctor

/-- The mapped generator and reader are actual coefficient images followed by native comparisons. -/
def mappedGenerator : Z' ⟶ (mappingCone f').X 0 :=
  coefficientFunctor.map sourceGenerator ≫ sourceComparison.hom.f 0

def mappedReader : (mappingCone ψ').X 0 ⟶ Z' :=
  targetComparison.inv.f 0 ≫ coefficientFunctor.map targetReader₀

def mappedConeMap : mappingCone f' ⟶ mappingCone ψ' :=
  mappingCone.mapOfHomotopy mappedSquare.witness

lemma native_transport :
    (coefficientFunctor.mapHomologicalComplex shape).map coneMap ≫ targetComparison.hom =
      sourceComparison.hom ≫ mappedConeMap :=
  HomologicalComplex.HomotopySquare.mapOfHomotopy_mapCoefficients coefficientFunctor diskSquare

lemma mappedGenerator_reader : mappedGenerator ≫ mappedConeMap.f 0 ≫ mappedReader = 𝟙 Z' := by
  have h := congrArg (fun a => a.f 0) native_transport
  simp only [HomologicalComplex.comp_f] at h
  calc
    mappedGenerator ≫ mappedConeMap.f 0 ≫ mappedReader =
        coefficientFunctor.map sourceGenerator ≫ sourceComparison.hom.f 0 ≫
          mappedConeMap.f 0 ≫ targetComparison.inv.f 0 ≫
          coefficientFunctor.map targetReader₀ := by
      simp only [mappedGenerator, mappedReader, Category.assoc]
    _ = coefficientFunctor.map sourceGenerator ≫
        ((coefficientFunctor.mapHomologicalComplex shape).map coneMap).f 0 ≫
          targetComparison.hom.f 0 ≫ targetComparison.inv.f 0 ≫
          coefficientFunctor.map targetReader₀ := by
      simpa only [Category.assoc] using
        congrArg (fun a => coefficientFunctor.map sourceGenerator ≫ a ≫
          targetComparison.inv.f 0 ≫ coefficientFunctor.map targetReader₀) h.symm
    _ = coefficientFunctor.map (sourceGenerator ≫ coneMap.f 0 ≫ targetReader₀) := by
      have hcomp := congrArg (fun a => a.f 0) targetComparison.hom_inv_id
      simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hcomp
      simp only [Category.assoc, reassoc_of% hcomp, Category.id_comp, Functor.map_comp]
      rfl
    _ = 𝟙 Z' := by
      rw [← Category.assoc, generator_coneMap, targetCycle_reader, Functor.map_id]

lemma mapped_witness_value :
    coefficientFunctor.map (σF.inv) ≫ mappedSquare.witness.hom 1 0 ≫
        coefficientFunctor.map (σD₀.hom) = -𝟙 Z' := by
  rw [HomologicalComplex.HomotopySquare.mapCoefficients_witness_hom,
    ← coefficientFunctor.map_comp, ← coefficientFunctor.map_comp, diskSquare_witness]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, coefficientFunctor.map_neg, Functor.map_id]

example : (mappedGenerator ≫ mappedConeMap.f 0 ≫ mappedReader).hom 2 = (2 : ℤ) := by
  rw [mappedGenerator_reader]
  simp

example : (mappedGenerator ≫ mappedConeMap.f 0).hom 2 ≠ 0 := by
  intro h
  have hp := congrArg (fun x => mappedReader.hom x) h
  have hr : mappedReader.hom ((mappedGenerator ≫ mappedConeMap.f 0).hom 2) = (2 : ℤ) := by
    simpa only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
      AddCommGrpCat.hom_id, AddMonoidHom.id_apply] using
        congrArg (fun a => a.hom 2) mappedGenerator_reader
  rw [hr, map_zero] at hp
  norm_num at hp

example :
    (coefficientFunctor.map (σF.inv) ≫ mappedSquare.witness.hom 1 0 ≫
      coefficientFunctor.map (σD₀.hom)).hom 1 = (-1 : ℤ) := by
  rw [mapped_witness_value]
  simp

end MathlibExtTest.IntegerSquareCoefficients
