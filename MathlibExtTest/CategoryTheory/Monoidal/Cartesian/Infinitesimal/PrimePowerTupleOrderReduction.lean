/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerTupleOrderReduction
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-! In the order-two reduction from modulus sixteen to modulus eight, `(4,8)` maps
to `(4,0)`, but the admissible target tuple `(4,2)` has no preimage. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped MonObj RingObj

namespace PrimePowerTupleOrderReductionTests

open higherInfinitesimalsTuple

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Large := ZMod 16
private abbrev Small := ZMod 8
private abbrev D (A : Type) [CommRing A] := higherInfinitesimalsTuple A 2 2
private abbrev reduce := ZMod.castHom (by decide : 8 ∣ 16) Small
private abbrev diskMap : D Large ⟶ D Small :=
  primePowerTupleReduction (p := 2) (m := 3) (n := 4) (by decide) (by decide) (by decide)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) 2 2

private def point {A : Type} [CommRing A] (values : Fin 2 → A)
    (words : ∀ i j l, values i * values j * values l = 0) : PUnit ⟶ D A :=
  lift A 2 2 (fun i ↦ ↾fun _ ↦ values i) (by
    intro w
    rw [Fin.prod_univ_three]
    exact ConcreteCategory.ext_apply fun _ ↦ words (w 0) (w 1) (w 2))

private theorem point_coord {A : Type} [CommRing A] (values : Fin 2 → A)
    (words : ∀ i j l, values i * values j * values l = 0) (i : Fin 2) :
    coord A 2 2 i (point values words PUnit.unit) = values i := by
  have h : point values words ≫ coord A 2 2 i = (↾fun _ ↦ values i) := lift_coord A 2 2 _ _ i
  exact ConcreteCategory.congr_hom h PUnit.unit

private theorem read_reduction (x : D Large) (i : Fin 2) :
    coord Small 2 2 i (diskMap x) = reduce (coord Large 2 2 i x) := by
  have h : diskMap ≫ coord Small 2 2 i = coord Large 2 2 i ≫ (↾fun a ↦ reduce a) := by
    unfold diskMap primePowerTupleReduction
    exact lift_coord _ _ _ _ _ _
  exact ConcreteCategory.congr_hom h x

private def sourceValue (i : Fin 2) : Large := ![4, 8] i
private def wrongValue (i : Fin 2) : Small := ![4, 2] i
private theorem sourceWords : ∀ i j l, sourceValue i * sourceValue j * sourceValue l = 0 :=
  by decide
private theorem wrongWords : ∀ i j l, wrongValue i * wrongValue j * wrongValue l = 0 :=
  by decide

/-- The literal reduction retains the first nonzero coordinate and kills the second. -/
example :
    coord Small 2 2 0 (diskMap (point sourceValue sourceWords PUnit.unit)) = 4 ∧
    coord Small 2 2 1 (diskMap (point sourceValue sourceWords PUnit.unit)) = 0 := by
  constructor
  · rw [read_reduction, point_coord]; decide
  · rw [read_reduction, point_coord]; decide

/-- The second coordinate of the independently constructed target tuple cannot lift. -/
example : ¬ ∃ x : D Large, diskMap x = point wrongValue wrongWords PUnit.unit := by
  rintro ⟨x, hx⟩
  have hread : reduce (coord Large 2 2 1 x) = 2 :=
    (read_reduction x 1).symm.trans
      ((congrArg (coord Small 2 2 1) hx).trans (point_coord wrongValue wrongWords 1))
  let q : D Large ⟶ Large := coord Large 2 2 1
  have h := prod_coord Large 2 2 (𝟙 (D Large)) (fun _ ↦ (1 : Fin 2))
  simp only [Category.id_comp] at h
  change (∏ _ : Fin 3, q) = 0 at h
  rw [Fin.prod_univ_three] at h
  have hc : q x * q x * q x = 0 := congrArg (fun f : D Large ⟶ Large ↦ f x) h
  let e := ZMod.finEquiv 16
  have obstruction : ∀ a : Fin 16, e a * e a * e a = 0 → reduce (e a) ≠ 2 := by decide
  have ho := obstruction (e.symm (q x))
  rw [e.apply_symm_apply] at ho
  exact ho hc hread

end PrimePowerTupleOrderReductionTests
