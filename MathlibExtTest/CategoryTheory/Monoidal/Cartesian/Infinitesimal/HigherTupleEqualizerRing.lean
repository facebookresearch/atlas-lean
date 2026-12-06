/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleEqualizerRing
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
# Order-two tuples on the equalizer of the two ring projections

The diagonal in `ZMod 8 × ZMod 8` equalizes the two projections. Its order-two tuples can
have nonzero squares. An off-diagonal tuple with vanishing cubic words is not in the equalizer.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace HigherTupleEqualizerRingTest

open higherInfinitesimalsTuple (coord map_coord equalizerRingIso equalizerRingIso_hom_ι_assoc
  equalizerRingIso_inv_map_assoc)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 8
private abbrev B := A × A
private abbrev T := 𝟙_ Type
private abbrev L (X : Type) [CommRing X] := higherInfinitesimalsTuple X 2 2

private def asInternal {X Y : Type} [CommRing X] [CommRing Y] (m : X →+* Y) :
    CommRingObjCat.mk X ⟶ CommRingObjCat.mk Y where
  hom := ↾fun x ↦ m x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ m.map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ m.map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ m.map_add p.1 p.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ m.map_mul p.1 p.2) }

private abbrev f := asInternal (RingHom.fst A A)
private abbrev g := asInternal (RingHom.snd A A)
private abbrev diagonal := asInternal ((RingHom.id A).prod (RingHom.id A))

private theorem diagonalCondition : diagonal.hom ≫ f.hom = diagonal.hom ≫ g.hom := rfl

private def carrierEqualizer : IsLimit (Fork.ofι diagonal.hom diagonalCondition) := by
  apply Types.typeEqualizerOfUnique
  intro y hy
  change y.1 = y.2 at hy
  refine ⟨y.1, Prod.ext rfl hy, ?_⟩
  intro x hx
  exact congrArg Prod.fst hx

private abbrev leftMap := higherInfinitesimalsTuple.map 2 2 f
private abbrev rightMap := higherInfinitesimalsTuple.map 2 2 g
private abbrev Q := equalizer leftMap rightMap
private abbrev comparison : L A ≅ Q := equalizerRingIso 2 2 diagonalCondition carrierEqualizer

private def point {X : Type} [CommRing X] (value : Fin 2 → X)
    (cubic : ∀ a b c : Fin 2, value a * value b * value c = 0) : T ⟶ L X :=
  higherInfinitesimalsTuple.lift X 2 2 (fun i ↦ ↾fun _ ↦ value i) (by
    intro word
    apply ConcreteCategory.hom_ext
    intro stage
    rw [Fin.prod_univ_three]
    exact cubic (word 0) (word 1) (word 2))

private theorem point_coord {X : Type} [CommRing X] (value : Fin 2 → X)
    (cubic : ∀ a b c : Fin 2, value a * value b * value c = 0) (i : Fin 2) :
    (point value cubic ≫ coord X 2 2 i) PUnit.unit = value i :=
  ConcreteCategory.congr_hom (higherInfinitesimalsTuple.lift_coord X 2 2 _ _ i) PUnit.unit

private def value (i : Fin 2) : A := if i = 0 then 2 else 6
private theorem cubic : ∀ a b c : Fin 2, value a * value b * value c = 0 := by decide
private abbrev sourcePoint := point value cubic

private theorem forward_coord (i : Fin 2) :
    (sourcePoint ≫ comparison.hom ≫ equalizer.ι leftMap rightMap ≫ coord B 2 2 i) PUnit.unit =
      (value i, value i) := by
  have h := (equalizerRingIso_hom_ι_assoc 2 2 diagonalCondition carrierEqualizer
    (coord B 2 2 i)).trans (map_coord 2 2 diagonal i)
  rw [h]
  exact congrArg (fun x ↦ (x, x)) (point_coord value cubic i)

example : ((sourcePoint ≫ comparison.hom ≫ equalizer.ι leftMap rightMap ≫
    coord B 2 2 0) PUnit.unit).1 ^ 2 ≠ 0 := by
  rw [forward_coord]
  decide

private def diagonalValue (i : Fin 2) : B := if i = 0 then (6, 6) else (2, 2)
private theorem diagonalCubic :
    ∀ a b c : Fin 2, diagonalValue a * diagonalValue b * diagonalValue c = 0 := by decide
private abbrev diagonalPoint := point diagonalValue diagonalCubic

private theorem compatible : diagonalPoint ≫ leftMap = diagonalPoint ≫ rightMap := by
  apply higherInfinitesimalsTuple.hom_ext A 2 2
  intro i
  apply ConcreteCategory.hom_ext
  intro stage
  cases stage
  have hl : leftMap ≫ coord A 2 2 i = coord B 2 2 i ≫ f.hom := map_coord 2 2 f i
  have hr : rightMap ≫ coord A 2 2 i = coord B 2 2 i ≫ g.hom := map_coord 2 2 g i
  simp only [Category.assoc, hl, hr]
  change ((diagonalPoint ≫ coord B 2 2 i) PUnit.unit).1 =
    ((diagonalPoint ≫ coord B 2 2 i) PUnit.unit).2
  rw [point_coord]
  exact (by decide : ∀ j : Fin 2, (diagonalValue j).1 = (diagonalValue j).2) i

private abbrev equalizerPoint : T ⟶ Q := equalizer.lift diagonalPoint compatible

private theorem inverse_coord (i : Fin 2) :
    (equalizerPoint ≫ comparison.inv ≫ coord A 2 2 i) PUnit.unit = (diagonalValue i).1 := by
  have h : comparison.inv ≫ coord A 2 2 i ≫ diagonal.hom =
      equalizer.ι leftMap rightMap ≫ coord B 2 2 i :=
    (congrArg (fun m ↦ comparison.inv ≫ m) (map_coord 2 2 diagonal i).symm).trans
      (equalizerRingIso_inv_map_assoc 2 2 diagonalCondition carrierEqualizer _)
  have hh : equalizerPoint ≫ comparison.inv ≫ coord A 2 2 i ≫ diagonal.hom =
      diagonalPoint ≫ coord B 2 2 i := by
    rw [h]
    exact equalizer.lift_ι_assoc diagonalPoint compatible _
  exact (congrArg (fun m : T ⟶ B ↦ (m PUnit.unit).1) hh).trans
    (congrArg Prod.fst (point_coord diagonalValue diagonalCubic i))

example : (equalizerPoint ≫ comparison.inv ≫ coord A 2 2 0) PUnit.unit = 6 ∧
    (equalizerPoint ≫ comparison.inv ≫ coord A 2 2 1) PUnit.unit = 2 :=
  ⟨inverse_coord 0, inverse_coord 1⟩

example : (sourcePoint ≫ comparison.hom) ≫ comparison.inv = sourcePoint := by simp
example : (equalizerPoint ≫ comparison.inv) ≫ comparison.hom = equalizerPoint := by simp

private def offValue (i : Fin 2) : B := if i = 0 then (2, 0) else (6, 2)
private theorem offCubic : ∀ a b c : Fin 2, offValue a * offValue b * offValue c = 0 := by decide
private abbrev offPoint := point offValue offCubic

/-- Even though all cubic words vanish, the unequal projected tuples prevent an equalizer lift. -/
example : ¬ ∃ x : T ⟶ Q, x ≫ equalizer.ι leftMap rightMap = offPoint := by
  rintro ⟨x, hx⟩
  have h : offPoint ≫ leftMap = offPoint ≫ rightMap := by
    rw [← hx, Category.assoc, Category.assoc, equalizer.condition]
  have hh := congrArg (fun m : T ⟶ L A ↦ (m ≫ coord A 2 2 0) PUnit.unit) h
  have hl : leftMap ≫ coord A 2 2 0 = coord B 2 2 0 ≫ f.hom := map_coord 2 2 f 0
  have hr : rightMap ≫ coord A 2 2 0 = coord B 2 2 0 ≫ g.hom := map_coord 2 2 g 0
  simp only [Category.assoc, hl, hr] at hh
  change ((offPoint ≫ coord B 2 2 0) PUnit.unit).1 =
    ((offPoint ≫ coord B 2 2 0) PUnit.unit).2 at hh
  rw [point_coord] at hh
  exact (by decide : (offValue 0).1 ≠ (offValue 0).2) hh

end HigherTupleEqualizerRingTest
