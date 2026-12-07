/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackSelection
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
The reduction modulo four sends the distinct square-zero values `6`, `18`, and `30`
in `ZMod 36` to `2`. Selecting `(2,0,2,0)` repeats `30` and `6`, omits `18`, and
retains the nonzero base coordinate even when the new index type is empty.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroWidePullbackSelectionTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev B := ZMod 4
private abbrev F := ZMod 36
private abbrev I := Fin 3
private abbrev reduction : F →+* B := ZMod.castHom (by decide : 4 ∣ 36) B
private abbrev D (A : Type) [Ring A] := firstOrderInfinitesimals A

private def internal {A A' : Type} [Ring A] [Ring A'] (f : A →+* A') :
    RingObjCat.mk A ⟶ RingObjCat.mk A' where
  hom := ↾fun x ↦ f x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_add x.1 x.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_mul x.1 x.2) }

private def compatibleRing (J : Type) : Subring (B × (J → F)) where
  carrier := {x | ∀ j, reduction (x.2 j) = x.1}
  zero_mem' j := reduction.map_zero
  one_mem' j := reduction.map_one
  add_mem' {a b} ha hb j := by
    change reduction (a.2 j + b.2 j) = a.1 + b.1
    rw [map_add, ha j, hb j]
  mul_mem' {a b} ha hb j := by
    change reduction (a.2 j * b.2 j) = a.1 * b.1
    rw [map_mul, ha j, hb j]
  neg_mem' {a} ha j := by
    change reduction (-a.2 j) = -a.1
    rw [map_neg, ha j]

private abbrev P (J : Type) := ↥(compatibleRing J)

private def toBase (J : Type) : P J →+* B where
  toFun x := x.val.1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def toFactor (J : Type) (j : J) : P J →+* F where
  toFun x := x.val.2 j
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private abbrev b (J : Type) := internal (toBase J)
private abbrev p (J : Type) (j : J) := internal (toFactor J j)
private abbrev f (J : Type) (_ : J) := internal reduction
private theorem compatible (J : Type) (j : J) : (p J j).hom ≫ (f J j).hom = (b J).hom :=
  ConcreteCategory.hom_ext _ _ (fun t ↦ t.property j)

private def carrierLimit (J : Type) :
    IsLimit (WidePullbackCone.mk (b J).hom (fun j ↦ (p J j).hom) (compatible J)) := by
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ ↾fun x ↦ ⟨(s.base x, fun j ↦ s.π j x),
    fun j ↦ congrArg (fun k : s.pt ⟶ B ↦ k x) (s.condition j)⟩) ?_ ?_ ?_
  · intro s
    rfl
  · intro s j
    rfl
  · intro s m hb hp
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Prod.ext (congrArg (fun k : s.pt ⟶ B ↦ k x) hb)
      (funext fun j ↦ congrArg (fun k : s.pt ⟶ F ↦ k x) (hp j))

private abbrev diskArrows (J : Type) (j : J) := map (f J j).hom
private abbrev Q (J : Type) := widePullback (D B) (fun _ : J ↦ D F) (diskArrows J)
private abbrev comparison (J : Type) : D (P J) ≅ Q J :=
  diskWidePullbackIso (compatible J) (carrierLimit J)

private def value (j : I) : F := if j = 0 then 6 else if j = 1 then 18 else 30
private theorem value_sq (j : I) : value j * value j = 0 := by fin_cases j <;> decide
private theorem value_base (j : I) : reduction (value j) = 2 := by fin_cases j <;> decide
private def sourceValue : P I := ⟨(2, value), value_base⟩
private theorem source_sq : sourceValue * sourceValue = 0 :=
  Subtype.ext (Prod.ext (by decide : (2 : B) * 2 = 0) (funext value_sq))

private abbrev T := 𝟙_ Type
private def point : T ⟶ D (P I) :=
  lift (↾fun _ ↦ sourceValue) (ConcreteCategory.hom_ext _ _ (fun _ ↦ source_sq))
private theorem point_coord : ι (P I) (point PUnit.unit) = sourceValue := by
  change (point ≫ ι (P I)) PUnit.unit = sourceValue
  rw [point, lift_ι]
  rfl

private abbrev carrierSelect {J : Type} (u : J → I) :=
  wideRingPullbackSelect u (f := f I) (b I) (p I) (compatible I)
    (b J) (p J) (compatible J) (carrierLimit J)

private def diskSelect {J : Type} (u : J → I) : Q I ⟶ Q J :=
  WidePullback.lift (WidePullback.base (diskArrows I)) (fun j ↦ WidePullback.π (diskArrows I) (u j))
    (fun j ↦ WidePullback.π_arrow (diskArrows I) (u j))

private def carrierFirst {J : Type} (u : J → I) : T ⟶ Q J :=
  point ≫ map (carrierSelect u).hom ≫ (comparison J).hom
private def diskFirst {J : Type} (u : J → I) : T ⟶ Q J :=
  point ≫ (comparison I).hom ≫ diskSelect u

private def readBase {J : Type} (path : T ⟶ Q J) : B :=
  (path ≫ WidePullback.base (diskArrows J) ≫ ι B) PUnit.unit
private def readFactor {J : Type} (path : T ⟶ Q J) (j : J) : F :=
  (path ≫ WidePullback.π (diskArrows J) j ≫ ι F) PUnit.unit

private theorem comparisonBase (J : Type) :
    (comparison J).hom ≫ WidePullback.base (diskArrows J) ≫ ι B = ι (P J) ≫ (b J).hom :=
  (diskWidePullbackIso_hom_base_assoc (compatible J) (carrierLimit J) (ι B)).trans
    (map_ι (b J).hom)

private theorem comparisonFactor (J : Type) (j : J) :
    (comparison J).hom ≫ WidePullback.π (diskArrows J) j ≫ ι F = ι (P J) ≫ (p J j).hom :=
  (diskWidePullbackIso_hom_π_assoc (compatible J) (carrierLimit J) j (ι F)).trans
    (map_ι (p J j).hom)

private theorem carrierBase {J : Type} (u : J → I) : readBase (carrierFirst u) = 2 := by
  have h : (carrierSelect u).hom ≫ (b J).hom = (b I).hom :=
    WidePullbackCone.IsLimit.lift_base (carrierLimit J) _ _ _
  have he : map (carrierSelect u).hom ≫ ι (P J) ≫ (b J).hom = ι (P I) ≫ (b I).hom := by
    rw [← Category.assoc, map_ι, Category.assoc, h]
  have hpath := (congrArg (fun k : D (P J) ⟶ B ↦ point ≫ map (carrierSelect u).hom ≫ k)
    (comparisonBase J)).trans (congrArg (fun k : D (P I) ⟶ B ↦ point ≫ k) he)
  exact (ConcreteCategory.congr_hom hpath PUnit.unit).trans
    (congrArg (fun z : P I ↦ (b I).hom z) point_coord)

private theorem carrierFactor {J : Type} (u : J → I) (j : J) :
    readFactor (carrierFirst u) j = value (u j) := by
  have h : (carrierSelect u).hom ≫ (p J j).hom = (p I (u j)).hom :=
    WidePullbackCone.IsLimit.lift_π (carrierLimit J) _ _ _ j
  have he : map (carrierSelect u).hom ≫ ι (P J) ≫ (p J j).hom =
      ι (P I) ≫ (p I (u j)).hom := by
    rw [← Category.assoc, map_ι, Category.assoc, h]
  have hpath := (congrArg (fun k : D (P J) ⟶ F ↦ point ≫ map (carrierSelect u).hom ≫ k)
    (comparisonFactor J j)).trans (congrArg (fun k : D (P I) ⟶ F ↦ point ≫ k) he)
  exact (ConcreteCategory.congr_hom hpath PUnit.unit).trans
    (congrArg (fun z : P I ↦ (p I (u j)).hom z) point_coord)

private theorem diskBase {J : Type} (u : J → I) : readBase (diskFirst u) = 2 := by
  have h : diskSelect u ≫ WidePullback.base (diskArrows J) ≫ ι B =
      WidePullback.base (diskArrows I) ≫ ι B := WidePullback.lift_base_assoc _ _ _ _ _
  have hpath := (congrArg (fun k : Q I ⟶ B ↦ point ≫ (comparison I).hom ≫ k) h).trans
    (congrArg (fun k : D (P I) ⟶ B ↦ point ≫ k) (comparisonBase I))
  exact (ConcreteCategory.congr_hom hpath PUnit.unit).trans
    (congrArg (fun z : P I ↦ (b I).hom z) point_coord)

private theorem diskFactor {J : Type} (u : J → I) (j : J) :
    readFactor (diskFirst u) j = value (u j) := by
  have h : diskSelect u ≫ WidePullback.π (diskArrows J) j ≫ ι F =
      WidePullback.π (diskArrows I) (u j) ≫ ι F := WidePullback.lift_π_assoc _ _ _ _ j _
  have hpath := (congrArg (fun k : Q I ⟶ F ↦ point ≫ (comparison I).hom ≫ k) h).trans
    (congrArg (fun k : D (P I) ⟶ F ↦ point ≫ k) (comparisonFactor I (u j)))
  exact (ConcreteCategory.congr_hom hpath PUnit.unit).trans
    (congrArg (fun z : P I ↦ (p I (u j)).hom z) point_coord)

private def indices : Fin 4 → I := ![2, 0, 2, 0]

example : ¬ Function.Injective indices ∧ ¬ Function.Surjective indices := by
  constructor
  · intro h
    exact (by decide : (0 : Fin 4) ≠ 2) (h (by decide : indices 0 = indices 2))
  · intro h
    obtain ⟨j, hj⟩ := h 1
    exact (by decide : ∀ j, indices j ≠ 1) j hj

example : readBase (carrierFirst indices) = 2 ∧
    readFactor (carrierFirst indices) 0 = 30 ∧ readFactor (carrierFirst indices) 1 = 6 ∧
    readFactor (carrierFirst indices) 2 = 30 ∧ readFactor (carrierFirst indices) 3 = 6 := by
  simp only [carrierBase, carrierFactor]
  decide

example : readBase (diskFirst indices) = 2 ∧
    readFactor (diskFirst indices) 0 = 30 ∧ readFactor (diskFirst indices) 1 = 6 ∧
    readFactor (diskFirst indices) 2 = 30 ∧ readFactor (diskFirst indices) 3 = 6 := by
  simp only [diskBase, diskFactor]
  decide

private def emptySelection (j : Fin 0) : I := j.elim0

example : readBase (carrierFirst emptySelection) = 2 ∧ readBase (diskFirst emptySelection) = 2 :=
  ⟨carrierBase emptySelection, diskBase emptySelection⟩

example {J : Type} (u : J → I) : carrierFirst u = diskFirst u := by
  unfold carrierFirst diskFirst diskSelect
  rw [diskWidePullbackIso_select u (b I) (p I) (compatible I)
    (b J) (p J) (compatible J) (carrierLimit J) (carrierLimit I)]

end SquareZeroWidePullbackSelectionTest
