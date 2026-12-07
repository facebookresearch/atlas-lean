/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductRingNaturality
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductRing
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
# Reducing two order-two factors from modulo 64 to modulo 32

The factor tuples `(4,12)` and `(40,20)` reduce to `(4,12)` and `(8,20)`. The first mixed
quadratic word survives as `16`, whereas the second becomes zero.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleIndexedProductRingNaturalityTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private def asInternal {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    CommRingObjCat.mk A ⟶ CommRingObjCat.mk B where
  hom := ↾fun x ↦ f x
  isRingHom :=
    { zero_hom := by apply ConcreteCategory.hom_ext; exact fun _ ↦ f.map_zero
      one_hom := by apply ConcreteCategory.hom_ext; exact fun _ ↦ f.map_one
      add_hom := by apply ConcreteCategory.hom_ext; exact fun p ↦ f.map_add p.1 p.2
      mul_hom := by apply ConcreteCategory.hom_ext; exact fun p ↦ f.map_mul p.1 p.2 }

private abbrev A := ZMod 64
private abbrev B := ZMod 32
private abbrev P := Bool → A
private abbrev Q := Bool → B
private abbrev T := 𝟙_ Type
private abbrev D (S : Type) [CommRing S] := higherInfinitesimalsTuple S 2 2
private abbrev LA : Bool → Type := fun _ ↦ D A
private abbrev LB : Bool → Type := fun _ ↦ D B

private def p (b : Bool) : CommRingObjCat.mk P ⟶ CommRingObjCat.mk A :=
  asInternal (Pi.evalRingHom (fun _ : Bool ↦ A) b)
private def q (b : Bool) : CommRingObjCat.mk Q ⟶ CommRingObjCat.mk B :=
  asInternal (Pi.evalRingHom (fun _ : Bool ↦ B) b)
private abbrev hp : IsLimit (Fan.mk (P : Type) fun b ↦ (p b).hom) :=
  (Types.productLimitCone (fun _ : Bool ↦ A)).isLimit
private abbrev hq : IsLimit (Fan.mk (Q : Type) fun b ↦ (q b).hom) :=
  (Types.productLimitCone (fun _ : Bool ↦ B)).isLimit

private abbrev reduction : A →+* B := ZMod.castHom (by decide : 32 ∣ 64) B
private def f (_ : Bool) : CommRingObjCat.mk A ⟶ CommRingObjCat.mk B := asInternal reduction
private def g : CommRingObjCat.mk P ⟶ CommRingObjCat.mk Q :=
  asInternal (RingHom.pi fun b : Bool ↦ reduction.comp (Pi.evalRingHom (fun _ : Bool ↦ A) b))

private theorem compatible (b : Bool) : g ≫ q b = p b ≫ f b := rfl

private def value (b : Bool) (i : Fin 2) : A :=
  if b then (if i = 0 then 40 else 20) else (if i = 0 then 4 else 12)

private def entry (i : Fin 2) : T ⟶ P := ↾fun _ b ↦ value b i

private theorem words (w : Fin 3 → Fin 2) : (∏ j, entry (w j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro _
  rw [Fin.prod_univ_three]
  funext b
  change value b (w 0) * value b (w 1) * value b (w 2) = 0
  have h : ∀ (b : Bool) (i j l : Fin 2), value b i * value b j * value b l = 0 := by decide
  exact h b (w 0) (w 1) (w 2)

private def point : T ⟶ D P := higherInfinitesimalsTuple.lift P 2 2 entry words
private abbrev sourceIso : D P ≅ ∏ᶜ LA := indexedProductRingIso 2 2 p hp
private abbrev targetIso : D Q ≅ ∏ᶜ LB := indexedProductRingIso 2 2 q hq
private def carrierFirst : T ⟶ ∏ᶜ LB := point ≫ higherInfinitesimalsTuple.map 2 2 g ≫ targetIso.hom
private def factorsFirst : T ⟶ ∏ᶜ LB :=
  point ≫ sourceIso.hom ≫ Limits.Pi.map (fun b ↦ higherInfinitesimalsTuple.map 2 2 (f b))

private def read (path : T ⟶ ∏ᶜ LB) (b : Bool) (i : Fin 2) : B :=
  (path ≫ Pi.π LB b ≫ coord B 2 2 i) PUnit.unit

private theorem read_carrier (b : Bool) (i : Fin 2) :
    read carrierFirst b i = reduction (value b i) := by
  unfold read carrierFirst targetIso indexedProductRingIso
  change ((point ≫ higherInfinitesimalsTuple.map 2 2 g ≫
    Pi.lift (fun b ↦ higherInfinitesimalsTuple.map 2 2 (q b))) ≫
      Pi.π LB b ≫ coord B 2 2 i) PUnit.unit = _
  simp only [Category.assoc, Pi.lift_comp_π_assoc]
  rw [map_coord, map_coord_assoc, point, lift_coord_assoc]
  rfl

private theorem read_factors (b : Bool) (i : Fin 2) :
    read factorsFirst b i = reduction (value b i) := by
  unfold read factorsFirst sourceIso indexedProductRingIso
  change ((point ≫ Pi.lift (fun b ↦ higherInfinitesimalsTuple.map 2 2 (p b)) ≫
    Limits.Pi.map (fun b ↦ higherInfinitesimalsTuple.map 2 2 (f b))) ≫
      Pi.π LB b ≫ coord B 2 2 i) PUnit.unit = _
  simp only [Category.assoc, Pi.map_π_assoc, Pi.lift_comp_π_assoc]
  rw [map_coord, map_coord_assoc, point, lift_coord_assoc]
  rfl

example : read carrierFirst false 0 = 4 ∧ read carrierFirst false 1 = 12 ∧
    read carrierFirst true 0 = 8 ∧ read carrierFirst true 1 = 20 := by
  simp only [read_carrier]
  decide

example : read factorsFirst false 0 = 4 ∧ read factorsFirst false 1 = 12 ∧
    read factorsFirst true 0 = 8 ∧ read factorsFirst true 1 = 20 := by
  simp only [read_factors]
  decide

example : read carrierFirst false 0 * read carrierFirst false 1 = 16 ∧
    read carrierFirst false 0 * read carrierFirst false 1 ≠ 0 := by
  simp only [read_carrier]
  decide

example : read factorsFirst false 0 * read factorsFirst false 1 = 16 ∧
    read factorsFirst true 0 * read factorsFirst true 1 = 0 := by
  simp only [read_factors]
  decide

example (b : Bool) : ¬ Function.Injective ((f b).hom : A → B) := by
  intro h
  exact (by decide : (0 : A) ≠ 32) (h (by decide : reduction 0 = reduction 32))

example : carrierFirst = factorsFirst := by
  unfold carrierFirst factorsFirst
  rw [indexedProductRingIso_naturality 2 2 p hp q hq g f compatible]

end HigherTupleIndexedProductRingNaturalityTest
