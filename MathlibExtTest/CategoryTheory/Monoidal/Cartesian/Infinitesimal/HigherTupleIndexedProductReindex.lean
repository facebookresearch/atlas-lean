/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductReindex
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductRing
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
# Repeating and dropping factors over `ZMod 64`

The selection `(2,0,2,0)` repeats two unequal factor tuples and omits the middle source
factor. The mixed product in the repeated third source factor survives as `48`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleIndexedProductReindexTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 64
private abbrev P := Fin 3 → A
private abbrev Q := Fin 4 → A
private abbrev T := 𝟙_ Type
private abbrev D (S : Type) [CommRing S] := higherInfinitesimalsTuple S 2 2
private abbrev Sources : Fin 3 → Type := fun _ ↦ D A
private abbrev Targets : Fin 4 → Type := fun _ ↦ D A
private def indices : Fin 4 → Fin 3 := ![2, 0, 2, 0]

private abbrev project {N : ℕ} (i : Fin N) : (Fin N → A) ⟶ A := ↾fun x ↦ x i
private instance {N : ℕ} (i : Fin N) : IsRingHom (project i) where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private def p (i : Fin 3) : CommRingObjCat.mk P ⟶ CommRingObjCat.mk A := ⟨project i⟩
private def q (j : Fin 4) : CommRingObjCat.mk Q ⟶ CommRingObjCat.mk A := ⟨project j⟩
private abbrev hp : IsLimit (Fan.mk (P : Type) fun i ↦ (p i).hom) :=
  (Types.productLimitCone (fun _ : Fin 3 ↦ A)).isLimit
private abbrev hq : IsLimit (Fan.mk (Q : Type) fun j ↦ (q j).hom) :=
  (Types.productLimitCone (fun _ : Fin 4 ↦ A)).isLimit

private def value (i : Fin 3) (j : Fin 2) : A :=
  if j = 0 then ![4, 8, 20] i else ![8, 16, 28] i

private def entry (j : Fin 2) : T ⟶ P := ↾fun _ i ↦ value i j

private theorem words (w : Fin 3 → Fin 2) : (∏ j, entry (w j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro _
  rw [Fin.prod_univ_three]
  funext i
  change value i (w 0) * value i (w 1) * value i (w 2) = 0
  have h : ∀ (i : Fin 3) (j l m : Fin 2), value i j * value i l * value i m = 0 := by decide
  exact h i (w 0) (w 1) (w 2)

private def point : T ⟶ D P := higherInfinitesimalsTuple.lift P 2 2 entry words
private abbrev sourceIso : D P ≅ ∏ᶜ Sources := indexedProductRingIso 2 2 p hp
private abbrev targetIso : D Q ≅ ∏ᶜ Targets := indexedProductRingIso 2 2 q hq
private abbrev carrierMap := indexedRingFactorMap indices p q hq
private def carrierFirst : T ⟶ ∏ᶜ Targets := point ≫ map 2 2 carrierMap ≫ targetIso.hom
private def factorsFirst : T ⟶ ∏ᶜ Targets :=
  point ≫ sourceIso.hom ≫ Limits.Pi.map' indices (fun _ ↦ 𝟙 (D A))

private def read (path : T ⟶ ∏ᶜ Targets) (j : Fin 4) (i : Fin 2) : A :=
  (path ≫ Pi.π Targets j ≫ coord A 2 2 i) PUnit.unit

private theorem read_carrier (j : Fin 4) (i : Fin 2) :
    read carrierFirst j i = value (indices j) i := by
  unfold read carrierFirst targetIso indexedProductRingIso
  change ((point ≫ map 2 2 carrierMap ≫ Pi.lift (fun j ↦ map 2 2 (q j))) ≫
    Pi.π Targets j ≫ coord A 2 2 i) PUnit.unit = _
  simp only [Category.assoc, Pi.lift_comp_π_assoc]
  rw [map_coord, map_coord_assoc, point, lift_coord_assoc]
  change (entry i ≫ Fan.IsLimit.lift hq (fun j ↦ (p (indices j)).hom) ≫
    (Fan.mk (Q : Type) (fun j ↦ (q j).hom)).proj j) PUnit.unit = _
  rw [Fan.IsLimit.fac]
  rfl

private theorem read_factors (j : Fin 4) (i : Fin 2) :
    read factorsFirst j i = value (indices j) i := by
  unfold read factorsFirst sourceIso indexedProductRingIso
  change ((point ≫ Pi.lift (fun i ↦ map 2 2 (p i)) ≫
    Limits.Pi.map' indices (fun _ ↦ 𝟙 (D A))) ≫
      Pi.π Targets j ≫ coord A 2 2 i) PUnit.unit = _
  simp only [Category.assoc, Pi.map'_comp_π_assoc, Category.id_comp, Pi.lift_comp_π_assoc]
  rw [map_coord, point, lift_coord_assoc]
  rfl

example : ¬ Function.Injective indices ∧ ¬ Function.Surjective indices := by
  constructor
  · intro h
    exact (by decide : (0 : Fin 4) ≠ 2) (h (by decide : indices 0 = indices 2))
  · intro h
    obtain ⟨j, hj⟩ := h 1
    have hn : ∀ j, indices j ≠ 1 := by decide
    exact hn j hj

example : read carrierFirst 0 0 = 20 ∧ read carrierFirst 1 0 = 4 ∧
    read carrierFirst 2 1 = 28 ∧ read carrierFirst 3 1 = 8 := by
  simp only [read_carrier]
  decide

example : read factorsFirst 0 0 = 20 ∧ read factorsFirst 1 0 = 4 ∧
    read factorsFirst 2 1 = 28 ∧ read factorsFirst 3 1 = 8 := by
  simp only [read_factors]
  decide

example : read carrierFirst 0 0 * read carrierFirst 0 1 = 48 ∧
    read carrierFirst 2 0 * read carrierFirst 2 1 ≠ 0 := by
  simp only [read_carrier]
  decide

example : read factorsFirst 0 0 * read factorsFirst 0 1 = 48 ∧
    read factorsFirst 2 0 * read factorsFirst 2 1 = 48 := by
  simp only [read_factors]
  decide

example : carrierFirst = factorsFirst := by
  unfold carrierFirst factorsFirst
  rw [indexedProductRingIso_reindex indices p q hq 2 2 hp]

end HigherTupleIndexedProductReindexTest
