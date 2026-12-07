/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductInjective
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
# A repeated factor and an omitted factor modulo eight

Both target labels select the first source factor. The first and second ring
projections jointly distinguish points on that source factor, though neither
alone does. The other source factor can vary without changing the output.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleIndexedProductInjectiveTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 8
private abbrev B := A × A
private abbrev P := Bool → B
private abbrev Q := Bool → A
private abbrev D (S : Type) [CommRing S] := higherInfinitesimalsTuple S 2 2

private def bundled {U V : Type} [CommRing U] [CommRing V] (f : U →+* V) :
    CommRingObjCat.mk U ⟶ CommRingObjCat.mk V where
  hom := ↾fun x ↦ f x
  isRingHom :=
    { zero_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_zero
      one_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_one
      add_hom := ConcreteCategory.ext_apply fun xy ↦ f.map_add xy.1 xy.2
      mul_hom := ConcreteCategory.ext_apply fun xy ↦ f.map_mul xy.1 xy.2 }

private abbrev selectFirst (_ : Bool) : Bool := false
private abbrev p (i : Bool) := bundled (Pi.evalRingHom (fun _ : Bool ↦ B) i)
private abbrev q (j : Bool) := bundled (Pi.evalRingHom (fun _ : Bool ↦ A) j)
private abbrev hp : IsLimit (Fan.mk (P : Type) fun i ↦ (p i).hom) :=
  (Types.productLimitCone (fun _ : Bool ↦ B)).isLimit
private abbrev hq : IsLimit (Fan.mk (Q : Type) fun j ↦ (q j).hom) :=
  (Types.productLimitCone (fun _ : Bool ↦ A)).isLimit
private def factor (j : Bool) : CommRingObjCat.mk B ⟶ CommRingObjCat.mk A :=
  bundled (if j then RingHom.snd A A else RingHom.fst A A)
private abbrev legs (j : Bool) := p (selectFirst j) ≫ factor j
private abbrev carrier := indexedRingFactorMap id legs q hq
private abbrev nativeMap := map 2 2 carrier

private def value (tag i : Bool) : Fin 2 → B :=
  if i then ![if tag then (2, 0) else 0, 0] else ![(2, 4), (2, 6)]
private def entry (tag : Bool) (i : Fin 2) : PUnit ⟶ P := ↾fun _ j ↦ value tag j i
private theorem words (tag : Bool) (w : Fin 3 → Fin 2) : (∏ j, entry tag (w j)) = 0 := by
  apply ConcreteCategory.ext_apply
  intro x
  rw [Fin.prod_univ_three]
  funext j
  change value tag j (w 0) * value tag j (w 1) * value tag j (w 2) = 0
  exact (by decide : ∀ b j (i₀ i₁ i₂ : Fin 2),
    value b j i₀ * value b j i₁ * value b j i₂ = 0) tag j (w 0) (w 1) (w 2)

private def point (tag : Bool) : PUnit ⟶ D P := lift P 2 2 (entry tag) (words tag)

private theorem read_input (tag j : Bool) (i : Fin 2) :
    coord P 2 2 i (point tag PUnit.unit) j = value tag j i := by
  have h := ConcreteCategory.congr_hom (lift_coord P 2 2 (entry tag) (words tag) i) PUnit.unit
  exact congrFun h j

private theorem read_output (tag j : Bool) (i : Fin 2) :
    coord Q 2 2 i (nativeMap (point tag PUnit.unit)) j = (factor j).hom (value tag false i) := by
  have h := ConcreteCategory.congr_hom (map_coord 2 2 carrier i) (point tag PUnit.unit)
  have hj := congrFun h j
  change _ = (q j).hom (carrier.hom (coord P 2 2 i (point tag PUnit.unit))) at hj
  have hleg := ConcreteCategory.congr_hom
    (congrArg CommRingObjCat.Hom.hom (indexedRingFactorMap_comp id legs q hq j))
    (coord P 2 2 i (point tag PUnit.unit))
  change (q j).hom (carrier.hom (coord P 2 2 i (point tag PUnit.unit))) =
    (factor j).hom (coord P 2 2 i (point tag PUnit.unit) false) at hleg
  exact hj.trans (hleg.trans (congrArg (factor j).hom (read_input tag false i)))

private def out (tag j : Bool) (i : Fin 2) : A := coord Q 2 2 i (nativeMap (point tag PUnit.unit)) j

/-- Read both actual outputs. The mixed word in the first output is nonzero. -/
example : out false false 0 = 2 ∧ out false false 1 = 2 ∧
    out false true 0 = 4 ∧ out false true 1 = 6 ∧ out false false 0 * out false false 1 = 4 := by
  have h₀₀ : out false false 0 = 2 := (read_output false false 0).trans (by decide)
  have h₀₁ : out false false 1 = 2 := (read_output false false 1).trans (by decide)
  have h₁₀ : out false true 0 = 4 := (read_output false true 0).trans (by decide)
  have h₁₁ : out false true 1 = 6 := (read_output false true 1).trans (by decide)
  exact ⟨h₀₀, h₀₁, h₁₀, h₁₁, by rw [h₀₀, h₀₁]; decide⟩

private theorem extPoint {U : Type} [CommRing U] {x y : D U}
    (h : ∀ i, coord U 2 2 i x = coord U 2 2 i y) : x = y := by
  let f : PUnit ⟶ D U := ↾fun _ ↦ x
  let g : PUnit ⟶ D U := ↾fun _ ↦ y
  have hfg : f = g := higherInfinitesimalsTuple.hom_ext U 2 2 fun i ↦
    ConcreteCategory.ext_apply fun _ ↦ h i
  exact ConcreteCategory.congr_hom hfg PUnit.unit

/-- Varying the omitted source factor changes an actual point but not the native image. -/
example : point false PUnit.unit ≠ point true PUnit.unit ∧
    nativeMap (point false PUnit.unit) = nativeMap (point true PUnit.unit) := by
  constructor
  · intro h
    have hh := congrArg (fun z : D P ↦ coord P 2 2 0 z true) h
    rw [read_input, read_input] at hh
    exact (by decide : value false true 0 ≠ value true true 0) hh
  · apply extPoint
    intro i
    funext j
    exact (read_output false j i).trans (read_output true j i).symm

/-- Neither of the two factor maps is injective, but together they separate the native
points of the repeated factor. -/
example (x y : D B) (h₀ : map 2 2 (factor false) x = map 2 2 (factor false) y)
    (h₁ : map 2 2 (factor true) x = map 2 2 (factor true) y) : x = y := by
  apply extPoint
  intro i
  apply Prod.ext
  · have h := congrArg (fun z : D A ↦ coord A 2 2 i z) h₀
    exact (ConcreteCategory.congr_hom (map_coord 2 2 (factor false) i) x).symm.trans
      (h.trans (ConcreteCategory.congr_hom (map_coord 2 2 (factor false) i) y))
  · have h := congrArg (fun z : D A ↦ coord A 2 2 i z) h₁
    exact (ConcreteCategory.congr_hom (map_coord 2 2 (factor true) i) x).symm.trans
      (h.trans (ConcreteCategory.congr_hom (map_coord 2 2 (factor true) i) y))

private def axisValue (j tag : Bool) : Fin 2 → B :=
  ![if tag then (if j then (2, 0) else (0, 2)) else 0, 0]
private def axisEntry (j tag : Bool) (i : Fin 2) : PUnit ⟶ B := ↾fun _ ↦ axisValue j tag i
private theorem axisWords (j tag : Bool) (w : Fin 3 → Fin 2) :
    (∏ i, axisEntry j tag (w i)) = 0 := by
  apply ConcreteCategory.ext_apply
  intro _
  rw [Fin.prod_univ_three]
  exact (by decide : ∀ j b (i₀ i₁ i₂ : Fin 2),
    axisValue j b i₀ * axisValue j b i₁ * axisValue j b i₂ = 0) j tag (w 0) (w 1) (w 2)

private def axis (j tag : Bool) : D B :=
  lift B 2 2 (axisEntry j tag) (axisWords j tag) PUnit.unit
private theorem read_axis (j tag : Bool) (i : Fin 2) :
    coord B 2 2 i (axis j tag) = axisValue j tag i :=
  ConcreteCategory.congr_hom (lift_coord B 2 2 (axisEntry j tag) (axisWords j tag) i) PUnit.unit

example (j : Bool) : ¬ Function.Injective (map 2 2 (factor j)) := by
  intro h
  have himage : map 2 2 (factor j) (axis j false) = map 2 2 (factor j) (axis j true) := by
    apply extPoint
    intro i
    have read (b : Bool) : coord A 2 2 i (map 2 2 (factor j) (axis j b)) =
        (factor j).hom (axisValue j b i) := by
      exact (ConcreteCategory.congr_hom (map_coord 2 2 (factor j) i) (axis j b)).trans
        (congrArg (factor j).hom (read_axis j b i))
    rw [read false, read true]
    cases j <;> fin_cases i <;> decide
  have hcoord := congrArg (fun z : D B ↦ coord B 2 2 0 z) (h himage)
  rw [read_axis, read_axis] at hcoord
  exact (by cases j <;> decide : axisValue j false 0 ≠ axisValue j true 0) hcoord

end HigherTupleIndexedProductInjectiveTests
