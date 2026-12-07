/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackSelectionFiberNaturality
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackSelectionFiber
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackSelectionFiber

/-!
On the Boolean stage, the omitted factor takes two values with different mixed products.
The nonidentity stage involution interchanges them and also moves the base tuple.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleSelectionFiberNaturalityTests

open HigherTupleWidePullbackSelectionFiberTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private def flip : Bool ⟶ Bool := ↾Bool.not
private def position (b : Bool) (i : Fin 2) : Fin 2 := if b then i.rev else i
private def choice (b : Bool) : Fin 3 := if b then 2 else 1

private def stagePoint {S : Type} [CommRing S] (a : Bool → Fin 2 → S)
    (ha : ∀ b i j k, a b i * a b j * a b k = 0) : Bool ⟶ D S :=
  lift S 2 2 (fun i ↦ ↾fun b ↦ a b i) (by
    intro word
    rw [Fin.prod_univ_three]
    exact ConcreteCategory.hom_ext _ _ fun b ↦ ha b (word 0) (word 1) (word 2))

private theorem stageCoord {S : Type} [CommRing S] (a : Bool → Fin 2 → S)
    (ha : ∀ b i j k, a b i * a b j * a b k = 0) (i : Fin 2) (b : Bool) :
    (stagePoint a ha ≫ coord S 2 2 i) b = a b i :=
  ConcreteCategory.congr_hom (lift_coord S 2 2 _ _ i) b

private abbrev bpoint := stagePoint (fun b i ↦ baseValues (position b i))
  (fun b i j k ↦ baseCubic (position b i) (position b j) (position b k))
private abbrev fpoint (m : Bool → Fin 3) := stagePoint (fun b i ↦ values (m b) (position b i))
  (fun b i j k ↦ cubic (m b) (position b i) (position b j) (position b k))

private theorem fpoint_base (m : Bool → Fin 3) : fpoint m ≫ map 2 2 ringMap = bpoint := by
  apply hom_ext B 2 2
  intro i
  apply ConcreteCategory.hom_ext
  intro b
  rw [Category.assoc, map_coord 2 2 ringMap, ← Category.assoc]
  change reduction ((fpoint m ≫ coord R 2 2 i) b) = _
  rw [stageCoord, stageCoord]
  exact reduces (m b) (position b i)

private def inputStage {J : Type} (m : J → Bool → Fin 3) : Bool ⟶ (cone J).pt :=
  WidePullbackCone.IsLimit.lift (limiting J) bpoint (fun j ↦ fpoint (m j))
    (fun j ↦ fpoint_base (m j))
private abbrev tot := inputStage (fun i : Bool ↦ if i then choice else fun _ ↦ 0)
private abbrev tgt (J : Type) := inputStage (fun (_ : J) (_ : Bool) ↦ 0)

private theorem stageBase {J : Type} (m : J → Bool → Fin 3) :
    inputStage m ≫ (cone J).base = bpoint := WidePullbackCone.IsLimit.lift_base (limiting J) _ _ _
private theorem stageFactor {J : Type} (m : J → Bool → Fin 3) (j : J) :
    inputStage m ≫ (cone J).π j = fpoint (m j) :=
  WidePullbackCone.IsLimit.lift_π (limiting J) _ _ _ j

private def given : { z : Bool ⟶ source.pt // z ≫ select Bool = tgt Bool } := by
  refine ⟨tot, ?_⟩
  apply WidePullbackCone.IsLimit.hom_ext (limiting Bool)
  · rw [Category.assoc, widePullbackTupleFactorMap_base, stageBase, stageBase]
  · intro j
    rw [Category.assoc, widePullbackTupleFactorMap_π, stageFactor, stageFactor]
    rfl

private def supplied (J : Type) : WideTupleSelectionFiberData f (selector (J := J)) 2 2
    (cone J) (tgt J) where
  omitted _ := ⟨fpoint choice, (fpoint_base choice).trans (stageBase _).symm⟩
  repeated j j' _ := by
    simp only [cast_eq]
    rw [stageFactor (fun (_ : J) (_ : Bool) ↦ 0) j, stageFactor (fun (_ : J) (_ : Bool) ↦ 0) j']

private abbrev equiv {J : Type} (y : Bool ⟶ (cone J).pt) :=
  wideTupleSelectionFiberEquiv f (selector (J := J)) 2 2 (cone J) y source
    (limiting Bool) (limiting J)
private abbrev moved (J : Type) := flip ≫ tgt J
private abbrev restrictSource (J : Type) :=
  wideTupleSelectionFiberPrecomp f (selector (J := J)) 2 2 (cone J) (tgt J) flip source (limiting J)
private abbrev restrictData (J : Type) :=
  WideTupleSelectionFiberData.precomp f (selector (J := J)) 2 2 (cone J) (tgt J) flip

private abbrev forwardBefore := equiv (moved Bool) (restrictSource Bool given)
private abbrev forwardAfter := restrictData Bool (equiv (tgt Bool) given)
private abbrev inverseBefore := (equiv (moved Bool)).symm (restrictData Bool (supplied Bool))
private abbrev inverseAfter := restrictSource Bool ((equiv (tgt Bool)).symm (supplied Bool))

private def mixedAt (z : Bool ⟶ D R) (b : Bool) : R :=
  (z ≫ coord R 2 2 0) b * (z ≫ coord R 2 2 1) b

private theorem forwardReadBefore :
    (forwardBefore.omitted (omitted Bool)).val = flip ≫ fpoint choice := by
  change (flip ≫ tot) ≫ source.π true = _
  rw [Category.assoc, stageFactor]
  rfl

private theorem forwardReadAfter :
    (forwardAfter.omitted (omitted Bool)).val = flip ≫ fpoint choice := by
  change flip ≫ tot ≫ source.π true = _
  rw [stageFactor]
  rfl

private theorem inverseReadBefore : inverseBefore.val ≫ source.π true = flip ≫ fpoint choice := by
  change (assembleFiber f selector 2 2 (cone Bool) (moved Bool) source (limiting Bool)
    (limiting Bool) (restrictData Bool (supplied Bool))).val ≫ source.π true = _
  rw [assembleFiber, WidePullbackCone.IsLimit.lift_π]
  unfold assembleLeg
  rw [dite_eq_right (show ¬ ∃ j : Bool, selector j = true from
    fun ⟨j, hj⟩ ↦ Bool.false_ne_true hj)]
  rfl

private theorem inverseReadAfter : inverseAfter.val ≫ source.π true = flip ≫ fpoint choice := by
  change (flip ≫ (assembleFiber f selector 2 2 (cone Bool) (tgt Bool) source (limiting Bool)
    (limiting Bool) (supplied Bool)).val) ≫ source.π true = _
  rw [Category.assoc, assembleFiber, WidePullbackCone.IsLimit.lift_π]
  unfold assembleLeg
  rw [dite_eq_right (show ¬ ∃ j : Bool, selector j = true from
    fun ⟨j, hj⟩ ↦ Bool.false_ne_true hj)]
  rfl

private theorem bothMixed : mixedAt (flip ≫ fpoint choice) false = 256 ∧
    mixedAt (flip ≫ fpoint choice) true = 384 := by
  unfold mixedAt
  change (fpoint choice ≫ coord R 2 2 0) true * (fpoint choice ≫ coord R 2 2 1) true = 256 ∧
    (fpoint choice ≫ coord R 2 2 0) false * (fpoint choice ≫ coord R 2 2 1) false = 384
  simp only [stageCoord]
  decide

example : (mixedAt (forwardBefore.omitted (omitted Bool)).val false = 256 ∧
      mixedAt (forwardBefore.omitted (omitted Bool)).val true = 384) ∧
    (mixedAt (forwardAfter.omitted (omitted Bool)).val false = 256 ∧
      mixedAt (forwardAfter.omitted (omitted Bool)).val true = 384) := by
  rw [forwardReadBefore, forwardReadAfter]
  exact ⟨bothMixed, bothMixed⟩

example : (mixedAt (inverseBefore.val ≫ source.π true) false = 256 ∧
      mixedAt (inverseBefore.val ≫ source.π true) true = 384) ∧
    (mixedAt (inverseAfter.val ≫ source.π true) false = 256 ∧
      mixedAt (inverseAfter.val ≫ source.π true) true = 384) := by
  rw [inverseReadBefore, inverseReadAfter]
  exact ⟨bothMixed, bothMixed⟩

private abbrev emptyInverse :=
  (equiv (moved (Fin 0))).symm (restrictData (Fin 0) (supplied (Fin 0)))

example : (emptyInverse.val ≫ source.base ≫ coord B 2 2 0) false = 0 ∧
    (emptyInverse.val ≫ source.base ≫ coord B 2 2 0) true = 8 := by
  have hb : emptyInverse.val ≫ source.base = moved (Fin 0) ≫ (cone (Fin 0)).base :=
    WidePullbackCone.IsLimit.lift_base (limiting Bool) _ _ _
  simp only [← Category.assoc, hb]
  have hh : moved (Fin 0) ≫ (cone (Fin 0)).base = flip ≫ bpoint := by
    change (flip ≫ tgt (Fin 0)) ≫ (cone (Fin 0)).base = _
    rw [Category.assoc, stageBase]
  rw [hh]
  change (bpoint ≫ coord B 2 2 0) true = 0 ∧ (bpoint ≫ coord B 2 2 0) false = 8
  simp only [stageCoord]
  decide

end HigherTupleSelectionFiberNaturalityTests
