/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.Algebra.Homology.MappingCylinderHomotopySquare
public import MathlibExtTest.Algebra.Homology.HomotopySquareIntegerDiskTests
public meta import Mathlib.Tactic.Ext
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# The cylinder sign in the actual integer disk square

The square with witness `-1` induces the cone vector `(1,-1)` and the cylinder
vector `(1,1)`. Its projection is a nonzero chain map into the identity disk,
with an actual null homotopy supplied by the cylinder deformation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open MathlibExtTest.IntegerHomotopySquare

namespace MathlibExtTest.IntegerSquareCylinder

private theorem previousDegree : ∀ j : ℤ, ∃ i, shape.Rel i j :=
  fun j => ⟨j - 1, by simp⟩

def M : mappingCylinder f ⟶ mappingCylinder ψ :=
  HomologicalComplex.HomotopySquare.cylinderMap diskSquare previousDegree

/-- The shifted source generator is preformed using the native cylinder inclusion. -/
def generator : Z ⟶ (mappingCylinder f).X 0 :=
  σF.inv ≫ mappingCylinder.inlX f 1 0 (by rfl)

/-- Both coordinate readers use the actual native defining cofiber. -/
def shiftedReader : (mappingCylinder ψ).X 0 ⟶ Z :=
  homotopyCofiber.fstX (mappingCylinder.arrow ψ) 0 1 (by rfl) ≫ σF.hom

def targetReader : (mappingCylinder ψ).X 0 ⟶ Z :=
  homotopyCofiber.sndX (mappingCylinder.arrow ψ) 0 ≫
    (biprod.snd : F ⊞ D ⟶ D).f 0 ≫ σD₀.hom

lemma generator_map : generator ≫ M.f 0 =
    σF.inv ≫ mappingCylinder.inlX ψ 1 0 (by rfl) +
      σD₀.inv ≫ (mappingCylinder.target ψ).f 0 := by
  rw [generator, Category.assoc,
    HomologicalComplex.HomotopySquare.inlX_cylinderMap diskSquare previousDegree 1 0 (by rfl)]
  simp only [diskSquare, HomologicalComplex.id_f, Category.id_comp, diskSquare_witness,
    Preadditive.comp_sub, Preadditive.comp_neg, Category.assoc,
    Iso.inv_hom_id_assoc, neg_neg, sub_eq_add_neg]

lemma generator_shifted_reader : generator ≫ M.f 0 ≫ shiftedReader = 𝟙 Z := by
  rw [← Category.assoc, generator_map]
  simp [shiftedReader, mappingCylinder.inlX, mappingCylinder.target,
    Preadditive.add_comp, Category.assoc]

lemma generator_target_reader : generator ≫ M.f 0 ≫ targetReader = 𝟙 Z := by
  rw [← Category.assoc, generator_map]
  simp [targetReader, mappingCylinder.inlX, mappingCylinder.target,
    Preadditive.add_comp, Category.assoc, HomologicalComplex.comp_f]

/-- The characteristic native projection kills the shifted source and reads the target. -/
lemma generator_projection_reader :
    generator ≫ M.f 0 ≫ (mappingCylinder.projection ψ).f 0 ≫ σD₀.hom = 𝟙 Z := by
  rw [← Category.assoc, ← Category.assoc, generator_map]
  simp [mappingCylinder.inlX_projection, mappingCylinder.target_projection,
    Preadditive.add_comp, Category.assoc, HomologicalComplex.comp_f]

/-- Projection naturality supplies the null homotopy without an outcome premise. -/
def projectionNullHomotopy : Homotopy (M ≫ mappingCylinder.projection ψ) 0 :=
  (HomologicalComplex.HomotopySquare.cylinderProjectionHomotopy diskSquare previousDegree).trans
    (Homotopy.ofEq (by simp [diskSquare]))

example : (generator ≫ M.f 0 ≫ shiftedReader).hom 1 = (1 : ℤ) := by
  rw [generator_shifted_reader]
  simp

example : (generator ≫ M.f 0 ≫ targetReader).hom 1 = (1 : ℤ) := by
  rw [generator_target_reader]
  simp

example : (generator ≫ M.f 0).hom 1 ≠ 0 := by
  intro h
  have hp := congrArg (fun x => shiftedReader.hom x) h
  have hr : shiftedReader.hom ((generator ≫ M.f 0).hom 1) = (1 : ℤ) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using congrArg (fun a => a.hom 1) generator_shifted_reader
  rw [hr, map_zero] at hp
  norm_num at hp

example : (generator ≫ M.f 0 ≫ (mappingCylinder.projection ψ).f 0 ≫ σD₀.hom).hom 1 =
    (1 : ℤ) := by rw [generator_projection_reader]; simp

example : M ≫ mappingCylinder.projection ψ ≠ 0 := by
  intro h
  have hp := congrArg (fun a => (generator ≫ a.f 0 ≫ σD₀.hom).hom 1) h
  simp only [HomologicalComplex.comp_f, Category.assoc] at hp
  rw [generator_projection_reader] at hp
  norm_num at hp

example : Homotopy (M ≫ mappingCylinder.projection ψ) 0 := projectionNullHomotopy

example : homologyMap (M ≫ mappingCylinder.projection ψ) 0 = 0 := by
  simpa using projectionNullHomotopy.homologyMap_eq 0

end MathlibExtTest.IntegerSquareCylinder
