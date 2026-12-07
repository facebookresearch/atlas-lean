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

private abbrev Mod4 := ZMod 4
private abbrev reduceTo4 := ZMod.castHom (by decide : 4 ∣ 16) Mod4
private abbrev saturatedMap : D Large ⟶ D Mod4 :=
  primePowerTupleReduction (p := 2) (m := 2) (n := 4) (by decide) (by decide) (by decide)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) 2 2

private def zeroPoint : PUnit ⟶ D Mod4 :=
  point (fun _ ↦ 0) (fun _ _ _ ↦ by simp)

/-- At saturation the entire map is constant at the native tuple lifted from zero
coordinates. This follows from the source's constant words and ordinary residue reduction. -/
example : saturatedMap = (↾fun _ ↦ zeroPoint PUnit.unit) := by
  apply higherInfinitesimalsTuple.hom_ext Mod4 2 2
  intro i
  apply ConcreteCategory.ext_apply
  intro x
  let q : D Large ⟶ Large := coord Large 2 2 i
  have h := prod_coord Large 2 2 (𝟙 (D Large)) (fun _ ↦ i)
  simp only [Category.id_comp] at h
  change (∏ _ : Fin 3, q) = 0 at h
  rw [Fin.prod_univ_three] at h
  have hc : q x * q x * q x = 0 := congrArg (fun f : D Large ⟶ Large ↦ f x) h
  let e := ZMod.finEquiv 16
  have hfinite : ∀ a : Fin 16, e a * e a * e a = 0 → reduceTo4 (e a) = 0 := by decide
  have hz := hfinite (e.symm (q x))
  rw [e.apply_symm_apply] at hz
  have hl : saturatedMap ≫ coord Mod4 2 2 i = q ≫ (↾fun a ↦ reduceTo4 a) := by
    unfold saturatedMap primePowerTupleReduction
    exact lift_coord _ _ _ _ _ _
  have ht : coord Mod4 2 2 i (zeroPoint PUnit.unit) = 0 := point_coord _ _ i
  exact (ConcreteCategory.congr_hom hl x).trans ((hz hc).trans ht.symm)

private def emptyPoint (A : Type) [CommRing A] : PUnit ⟶ higherInfinitesimalsTuple A 2 0 :=
  lift A 2 0 (fun i ↦ i.elim0) (fun w ↦ (w 0).elim0)

private abbrev emptyReduction :
    higherInfinitesimalsTuple Large 2 0 ⟶ higherInfinitesimalsTuple Small 2 0 :=
  primePowerTupleReduction (p := 2) (m := 3) (n := 4) (by decide) (by decide) (by decide)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) 2 0

/-- The independently lifted empty source tuple maps to the independently lifted empty
target tuple. In fact it is a preimage of any supplied target point at arity zero. -/
example : emptyPoint Large ≫ emptyReduction = emptyPoint Small ∧
    ∀ y : higherInfinitesimalsTuple Small 2 0,
      emptyReduction (emptyPoint Large PUnit.unit) = y := by
  have h : emptyPoint Large ≫ emptyReduction = emptyPoint Small :=
    higherInfinitesimalsTuple.hom_ext Small 2 0 (fun i ↦ i.elim0)
  refine ⟨h, fun y ↦ ?_⟩
  have hy : emptyPoint Small = (↾fun _ : PUnit ↦ y) :=
    higherInfinitesimalsTuple.hom_ext Small 2 0 (fun i ↦ i.elim0)
  exact ConcreteCategory.congr_hom (h.trans hy) PUnit.unit

end PrimePowerTupleOrderReductionTests
