/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleInverseImageCoherence
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public meta import Mathlib.Tactic.NormNum

/-!
# Integer sections under real-to-complex base change

For `Spec ℂ → Spec ℝ`, the identity étale object of `Spec ℝ` has a canonical geometric
lift to its base change. A skyscraper with integer coefficients in universe one gives an
actual section whose value at that lift is `3`. Direct image of coefficient doubling sends
this coordinate to `6`.

The inverse-image unit followed by direct image of its counit recovers the original section,
so this composite is nonzero. The section is built from native product coordinates before
any adjunction map is applied. Schemes and the geometric point lie in universe zero.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.DerivedSections

namespace MathlibExtTest.SmallEtaleBaseChangeInteger

private abbrev X := Spec (.of ℂ)
private abbrev Y := Spec (.of ℝ)
private abbrev f : X ⟶ Y := Spec.algebraMap ℝ ℂ
private abbrev U : Y.Etale := Scheme.Etale.mk (𝟙 Y)
private abbrev V : X.Etale := (smallEtaleBaseChange f).obj U
private abbrev Φ := Scheme.pointSmallEtale (𝟙 X)
private abbrev Z := AddCommGrpCat.of (ULift.{1} ℤ)
private abbrev Q := Φ.skyscraperSheafFunctor.obj Z
private abbrev D := (smallEtaleDirectImage.{0, 1} f).obj Q
private abbrev values : Φ.fiber.obj V → AddCommGrpCat.{1} := fun _ => Z

private def point : Φ.fiber.obj V := by
  change CategoryTheory.Over.mk (𝟙 X) ⟶
    CategoryTheory.Over.mk (pullback.snd (𝟙 Y) f)
  refine CategoryTheory.Over.homMk (pullback.lift f (𝟙 X) (by simp)) ?_
  exact pullback.lift_snd _ _ _

private def column : Z ⟶ Q.obj.obj (op V) :=
  Pi.lift (fun _ : Φ.fiber.obj V => (3 : ℕ) • (𝟙 Z))

private def section : D.obj.obj (op U) := by
  change Q.obj.obj (op V)
  exact column (ULift.up (1 : ℤ))

private def projection : D.obj.obj (op U) ⟶ Z := by
  change Q.obj.obj (op V) ⟶ Z
  exact Pi.π values point

private lemma section_value : projection section = ULift.up (3 : ℤ) := by
  have h : column ≫ projection = (3 : ℕ) • (𝟙 Z) :=
    Limits.Pi.lift_comp_π (f := values) (fun _ => (3 : ℕ) • (𝟙 Z)) point
  have hv := ConcreteCategory.congr_hom h (ULift.up (1 : ℤ))
  simpa only [ConcreteCategory.comp_apply] using hv

private abbrev double : Z ⟶ Z := (2 : ℕ) • (𝟙 Z)
private abbrev coefficientMap : Q ⟶ Q := Φ.skyscraperSheafFunctor.map double
private abbrev imageMap : D ⟶ D := (smallEtaleDirectImage.{0, 1} f).map coefficientMap

private lemma imageMap_projection :
    imageMap.hom.app (op U) ≫ projection = projection ≫ double := by
  rw [smallEtaleDirectImage_map_app]
  change Limits.Pi.map (fun _ : Φ.fiber.obj V => double) ≫ Pi.π values point =
    Pi.π values point ≫ double
  exact Limits.Pi.map_π (fun _ => double) point

private lemma imageMap_value :
    projection (imageMap.hom.app (op U) section) = ULift.up (6 : ℤ) := by
  have h := ConcreteCategory.congr_hom imageMap_projection section
  simp only [ConcreteCategory.comp_apply] at h
  have hd : double (ULift.up (3 : ℤ)) = ULift.up (6 : ℤ) := by
    change ULift.up (2 • (3 : ℤ)) = ULift.up (6 : ℤ)
    norm_num
  exact h.trans ((congrArg double section_value).trans hd)

private abbrev recovery : D ⟶ D :=
  (smallEtaleInverseImageUnit.{0, 1} f).app D ≫
    (smallEtaleDirectImage.{0, 1} f).map ((smallEtaleInverseImageCounit.{0, 1} f).app Q)

private lemma recovery_value :
    projection (recovery.hom.app (op U) section) = ULift.up (3 : ℤ) := by
  have h := congrArg (fun a : D ⟶ D => projection (a.hom.app (op U) section))
    (smallEtaleInverseImage_right_triangle.{0, 1} f Q)
  change projection (recovery.hom.app (op U) section) = projection section at h
  exact h.trans section_value

example : point.left ≫ V.hom = 𝟙 X := CategoryTheory.Over.w point

example : projection section = ULift.up (3 : ℤ) := section_value

example : projection (imageMap.hom.app (op U) section) = ULift.up (6 : ℤ) :=
  imageMap_value

example : projection (recovery.hom.app (op U) section) = ULift.up (3 : ℤ) :=
  recovery_value

example : section ≠ 0 := by
  intro h
  have he : ULift.up (3 : ℤ) = (0 : Z) :=
    section_value.symm.trans ((congrArg projection h).trans (map_zero projection))
  have hi := congrArg ULift.down he
  norm_num at hi

example : imageMap ≠ 0 := by
  intro h
  have he := imageMap_value
  rw [h] at he
  have hz : projection ((0 : D ⟶ D).hom.app (op U) section) = 0 := by simp
  have hi := congrArg ULift.down (hz.symm.trans he)
  norm_num at hi

example : recovery ≠ 0 := by
  intro h
  have he := recovery_value
  rw [h] at he
  have hz : projection ((0 : D ⟶ D).hom.app (op U) section) = 0 := by simp
  have hi := congrArg ULift.down (hz.symm.trans he)
  norm_num at hi

end MathlibExtTest.SmallEtaleBaseChangeInteger
