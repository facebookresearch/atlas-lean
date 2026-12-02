/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Grp
public import MathlibExt.AlgebraicGeometry.RelativeGroupLaw
import MathlibExt.AlgebraicGeometry.RelativeGroupLawReduced

/-!
# Group schemes in characteristic zero are smooth

* `AlgebraicGeometry.smooth_of_grpObj_of_charZero`: a group scheme locally of finite type over a
  field of characteristic zero is smooth (Cartier's theorem).

A group object in schemes over `Spec k` gives a relative group law on points
(`RelativeGroupLaw.ofGrpObj`), so this is `RelativeGroupLaw.smooth_of_charZero`.

Reference: the Stacks project, Groupoid Schemes, Lemma 39.8.2 (Tag 047N).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj CartesianMonoidalCategory

universe u

namespace AlgebraicGeometry

-- A group object in schemes over `Spec R` gives a relative group law: multiplication, identity
-- and inverse on points over a test scheme `t`. This goes the other way from
-- `RelativeGroupLaw.grpObjOverMk`.
noncomputable def RelativeGroupLaw.ofGrpObj {R : Type u} [CommRing R] {G : Scheme.{u}}
    (g : G ⟶ Spec (CommRingCat.of R)) [GrpObj (Over.mk g)] : RelativeGroupLaw R g where
  mul _ a b := lift a b ≫ μ
  one t := toUnit (Over.mk t) ≫ η
  inv _ a := a ≫ ι
  mul_assoc _ x y z := by
    rw [← lift_lift_assoc]
  one_mul _ x := by
    rw [lift_comp_one_left]
  mul_one _ x := by
    rw [lift_comp_one_right]
  inv_mul_cancel _ x := by
    exact GrpObj.lift_comp_inv_left x
  mul_natural _ _ _ _ x y := by
    rw [comp_lift_assoc]

/-- **Group schemes in characteristic zero are smooth.** Let `k` be a field of characteristic zero
and `G` a group scheme over `k` (a group object `Over.mk g` in schemes over `Spec k`) that is
locally of finite type over `k`. Then `G` is smooth over `k`. -/
theorem smooth_of_grpObj_of_charZero (k : Type u) [Field k] [CharZero k] {G : Scheme.{u}}
    (g : G ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType g] [GrpObj (Over.mk g)] :
    Smooth g :=
  RelativeGroupLaw.smooth_of_charZero k g (RelativeGroupLaw.ofGrpObj g)

end AlgebraicGeometry
