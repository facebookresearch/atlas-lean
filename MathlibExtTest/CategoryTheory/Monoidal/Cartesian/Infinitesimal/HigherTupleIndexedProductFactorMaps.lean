/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductFactorMaps
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
# Reducing selected factors of an indexed product

Three target factors have different moduli. The first and third receive the same
source factor by different reductions, and the middle target receives a different factor.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleIndexedProductSelectedFactorsTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev I := Fin 3
private abbrev J := Fin 3
private abbrev SourceRing := ZMod 1024
private def modulus : J → ℕ := ![512, 256, 128]
private abbrev TargetRing (j : J) := ZMod (modulus j)
private abbrev P := I → SourceRing
private abbrev Q := ∀ j, TargetRing j
private abbrev T := 𝟙_ Type
private abbrev D (S : Type) [CommRing S] := higherInfinitesimalsTuple S 3 2
private abbrev Sources : I → Type := fun _ ↦ D SourceRing
private abbrev Targets : J → Type := fun j ↦ D (TargetRing j)
private def indices : J → I := ![1, 0, 1]

private def project {K : Type} (F : K → Type) [∀ i, CommRing (F i)] (i : K) :
    CommRingObjCat.mk (∀ j, F j) ⟶ CommRingObjCat.mk (F i) where
  hom := ↾fun x ↦ x i
  isRingHom := { zero_hom := rfl, one_hom := rfl, add_hom := rfl, mul_hom := rfl }

private abbrev p (i : I) := project (fun _ : I ↦ SourceRing) i
private abbrev q (j : J) := project TargetRing j
private abbrev hp : IsLimit (Fan.mk (P : Type) fun i ↦ (p i).hom) :=
  (Types.productLimitCone (fun _ : I ↦ SourceRing)).isLimit
private abbrev hq : IsLimit (Fan.mk (Q : Type) fun j ↦ (q j).hom) :=
  (Types.productLimitCone TargetRing).isLimit

private theorem modulus_dvd : ∀ j, modulus j ∣ 1024 := by decide
private def reduction (j : J) : SourceRing →+* TargetRing j :=
  ZMod.castHom (modulus_dvd j) (TargetRing j)

private def ringMap (j : J) : CommRingObjCat.mk SourceRing ⟶ CommRingObjCat.mk (TargetRing j) where
  hom := ↾fun x ↦ reduction j x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ (reduction j).map_zero)
      add_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ (reduction j).map_add ab.1 ab.2)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ (reduction j).map_one)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ (reduction j).map_mul ab.1 ab.2) }

private def value : I → Fin 2 → SourceRing := ![![520, 24], ![40, 536], ![72, 24]]
private def entry (j : Fin 2) : T ⟶ P := ↾fun _ i ↦ value i j

private theorem words (w : Fin 4 → Fin 2) : (∏ j, entry (w j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro _
  rw [Fin.prod_univ_four]
  funext i
  change value i (w 0) * value i (w 1) * value i (w 2) * value i (w 3) = 0
  have h : ∀ (i : I) (j k l m : Fin 2), value i j * value i k * value i l * value i m = 0 :=
    by decide
  exact h i (w 0) (w 1) (w 2) (w 3)

private def point : T ⟶ D P := lift P 3 2 entry words
private abbrev sourceIso : D P ≅ ∏ᶜ Sources := indexedProductRingIso 3 2 p hp
private abbrev targetIso : D Q ≅ ∏ᶜ Targets := indexedProductRingIso 3 2 q hq
private abbrev legs (j : J) := p (indices j) ≫ ringMap j
private abbrev carrierMap := indexedRingFactorMap id legs q hq
private def carrierFirst : T ⟶ ∏ᶜ Targets := point ≫ map 3 2 carrierMap ≫ targetIso.hom
private def factorsFirst : T ⟶ ∏ᶜ Targets :=
  point ≫ sourceIso.hom ≫ Limits.Pi.map' indices (fun j ↦ map 3 2 (ringMap j))

private def read (path : T ⟶ ∏ᶜ Targets) (j : J) (i : Fin 2) : TargetRing j :=
  (path ≫ Pi.π Targets j ≫ coord (TargetRing j) 3 2 i) PUnit.unit

-- Read the actual carrier lift's chosen leg, then use the original tuple coordinate formula.
private theorem read_carrier (j : J) (i : Fin 2) :
    read carrierFirst j i = reduction j (value (indices j) i) := by
  have ht : targetIso.hom ≫ Pi.π Targets j = map 3 2 (q j) :=
    indexedProductRingIso_hom_π 3 2 q hq j
  unfold read carrierFirst
  simp only [Category.assoc, reassoc_of% ht]
  rw [map_coord, map_coord_assoc, point, lift_coord_assoc]
  change (entry i ≫ Fan.IsLimit.lift hq (fun j ↦ (legs j).hom) ≫
    (Fan.mk (Q : Type) (fun j ↦ (q j).hom)).proj j) PUnit.unit = _
  rw [Fan.IsLimit.fac]
  rfl

-- Read the corresponding factor directly from the native dependent product map.
private theorem read_factors (j : J) (i : Fin 2) :
    read factorsFirst j i = reduction j (value (indices j) i) := by
  have hs : sourceIso.hom ≫ Pi.π Sources (indices j) = map 3 2 (p (indices j)) :=
    indexedProductRingIso_hom_π 3 2 p hp (indices j)
  unfold read factorsFirst
  simp only [Category.assoc, Pi.map'_comp_π_assoc, reassoc_of% hs]
  rw [map_coord, map_coord_assoc, point, lift_coord_assoc]
  rfl

example : read carrierFirst 0 1 = 24 ∧ read carrierFirst 1 0 = 8 ∧ read carrierFirst 2 1 = 24 := by
  simp only [read_carrier]
  decide

example : read factorsFirst 0 1 = 24 ∧ read factorsFirst 1 0 = 8 ∧ read factorsFirst 2 1 = 24 := by
  simp only [read_factors]
  decide

example : read carrierFirst 0 0 * read carrierFirst 0 1 = 448 ∧
    read carrierFirst 1 0 * read carrierFirst 1 1 = 192 ∧
    read carrierFirst 2 0 * read carrierFirst 2 1 = 64 := by
  simp only [read_carrier]
  decide

example : read factorsFirst 0 0 * read factorsFirst 0 1 = 448 ∧
    read factorsFirst 1 0 * read factorsFirst 1 1 = 192 ∧
    read factorsFirst 2 0 * read factorsFirst 2 1 = 64 := by
  simp only [read_factors]
  decide

example : carrierFirst = factorsFirst := by
  unfold carrierFirst factorsFirst
  rw [indexedProductRingIso_selectedFactorMap indices p q hq ringMap 3 2 hp]

end HigherTupleIndexedProductSelectedFactorsTest
