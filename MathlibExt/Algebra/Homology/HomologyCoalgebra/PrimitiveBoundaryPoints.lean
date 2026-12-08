/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCoalgebra.PrimitiveBoundaryDisk
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The five-generator pointed cochain object

Three tensor-unit summands give degree-zero generators g, y and z.
The two-term disk contributes x in degree zero and e in degree one,
with d(x) = e and d(e) = 0. Biproduct inclusions and projections define
these generators and their coordinate functionals.
The x-coordinate functional is a cochain map, although x is not a cycle
and does not define a map from the tensor-unit complex.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample

local notation "MC" => ModuleCat.{0} ℤ
local notation "CC" => CochainComplex MC ℤ
local notation "U" => unitComplex

/-- The three degree-zero single summands. -/
abbrev vertices : CC := U ⊞ (U ⊞ U)

/-- The pointed cochain object formed from three degree-zero summands and the two-term disk. -/
abbrev object : CC := vertices ⊞ disk

/-- The degree-zero point g. -/
def g : U ⟶ object := (biprod.inl : U ⟶ vertices) ≫ (biprod.inl : vertices ⟶ object)

/-- The degree-zero primitive generator y. -/
def y : U ⟶ object :=
  (biprod.inl : U ⟶ U ⊞ U) ≫ (biprod.inr : U ⊞ U ⟶ vertices) ≫
    (biprod.inl : vertices ⟶ object)

/-- The degree-zero primitive generator z. -/
def z : U ⟶ object :=
  (biprod.inr : U ⟶ U ⊞ U) ≫ (biprod.inr : U ⊞ U ⟶ vertices) ≫
    (biprod.inl : vertices ⟶ object)

/-- The counit is the g-coordinate functional. -/
def counit : object ⟶ U :=
  (biprod.fst : object ⟶ vertices) ≫ (biprod.fst : vertices ⟶ U)

/-- The x-coordinate functional of the two-term disk. -/
def wordFunctional : object ⟶ U :=
  (biprod.snd : object ⟶ disk) ≫ diskFunctional

def yFunctional : object ⟶ U :=
  (biprod.fst : object ⟶ vertices) ≫ (biprod.snd : vertices ⟶ U ⊞ U) ≫ biprod.fst
def zFunctional : object ⟶ U :=
  (biprod.fst : object ⟶ vertices) ≫ (biprod.snd : vertices ⟶ U ⊞ U) ≫ biprod.snd

/-- The degree-one cycle e as a map from the single complex. -/
def e : degreeOne ⟶ object := diskCycle ≫ (biprod.inr : disk ⟶ object)

@[reassoc (attr := simp)] theorem g_counit : g ≫ counit = 𝟙 U := by simp [g, counit]
@[reassoc (attr := simp)] theorem y_counit : y ≫ counit = 0 := by simp [y, counit]
@[reassoc (attr := simp)] theorem z_counit : z ≫ counit = 0 := by simp [z, counit]
@[reassoc (attr := simp)] theorem g_word : g ≫ wordFunctional = 0 := by simp [g, wordFunctional]
@[reassoc (attr := simp)] theorem y_word : y ≫ wordFunctional = 0 := by simp [y, wordFunctional]
@[reassoc (attr := simp)] theorem z_word : z ≫ wordFunctional = 0 := by simp [z, wordFunctional]
@[reassoc (attr := simp)] theorem e_counit : e ≫ counit = 0 := by simp [e, counit]
@[reassoc (attr := simp)] theorem e_word : e ≫ wordFunctional = 0 := by simp [e, wordFunctional]

@[reassoc (attr := simp)] theorem y_yFunctional : y ≫ yFunctional = 𝟙 U := by simp [y, yFunctional]
@[reassoc (attr := simp)] theorem z_zFunctional : z ≫ zFunctional = 𝟙 U := by simp [z, zFunctional]
@[reassoc (attr := simp)] theorem g_yFunctional : g ≫ yFunctional = 0 := by simp [g, yFunctional]
@[reassoc (attr := simp)] theorem g_zFunctional : g ≫ zFunctional = 0 := by simp [g, zFunctional]
@[reassoc (attr := simp)] theorem y_zFunctional : y ≫ zFunctional = 0 := by simp [y, zFunctional]
@[reassoc (attr := simp)] theorem z_yFunctional : z ≫ yFunctional = 0 := by simp [z, yFunctional]

/-- Tensor-unit coordinates in degree zero. -/
def unitZeroIso : U.X 0 ≅ 𝟙_ MC := singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ MC)

/-- The degree-zero vector x, whose differential is e; it is not a cycle. -/
def xVector : 𝟙_ MC ⟶ object.X 0 :=
  diskZeroIso.inv ≫ (biprod.inr : disk ⟶ object).f 0

/-- The e vector in degree one. -/
def eVector : 𝟙_ MC ⟶ object.X 1 :=
  diskOneIso.inv ≫ (biprod.inr : disk ⟶ object).f 1

/-- The differential takes x to e. -/
theorem x_d : xVector ≫ object.d 0 1 = eVector := by
  rw [xVector, Category.assoc, (biprod.inr : disk ⟶ object).comm]
  rw [← Category.assoc]
  have hd : diskZeroIso.inv ≫ disk.d 0 1 = diskOneIso.inv := by
    apply (cancel_mono diskOneIso.hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id] using disk_d01
  rw [hd]
  rfl

/-- The x-coordinate of the degree-zero vector is one. -/
theorem x_word : xVector ≫ wordFunctional.f 0 ≫ unitZeroIso.hom = 𝟙 (𝟙_ MC) := by
  simp [xVector, wordFunctional, HomologicalComplex.comp_f, diskFunctional,
    mkHomToSingle_f, unitZeroIso, Category.assoc]

/-- The g-coordinate of the x vector is zero. -/
theorem x_counit : xVector ≫ counit.f 0 = 0 := by
  simp [xVector, counit, HomologicalComplex.comp_f, Category.assoc]

end HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample
