/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideSelectionInjective
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
Two different square-zero lifts in an omitted factor give a collision over the
nonzero base point 2. The other two factors have distinguishable values, even
when each is selected twice.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroWideSelectionInjectiveTests

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev Base := ZMod 4
private abbrev Factor := ZMod 36
private abbrev I := Fin 3
private abbrev T := 𝟙_ Type
private abbrev D (A : Type) [Ring A] := firstOrderInfinitesimals A
private abbrev reduction : Factor →+* Base := ZMod.castHom (by decide : 4 ∣ 36) Base

private def ringMap : RingObjCat.mk Factor ⟶ RingObjCat.mk Base where
  hom := ↾fun x ↦ reduction x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ reduction.map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ reduction.map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun xy ↦ reduction.map_add xy.1 xy.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun xy ↦ reduction.map_mul xy.1 xy.2) }

private abbrev ringArrows (J : Type) (_ : J) : Factor ⟶ Base := ringMap.hom
private abbrev arrows (J : Type) (j : J) := map (ringArrows J j)
private abbrev Q (J : Type) := widePullback (D Base) (fun _ : J ↦ D Factor) (arrows J)

private def point {A : Type} [Ring A] (r : A) (hr : r * r = 0) : T ⟶ D A :=
  lift (↾fun _ ↦ r) (ConcreteCategory.hom_ext _ _ (fun _ ↦ hr))

private theorem point_coord {A : Type} [Ring A] (r : A) (hr : r * r = 0) :
    (point r hr ≫ ι A) PUnit.unit = r := by
  rw [point, lift_ι]
  rfl

private def values (variant : Bool) (i : I) : Factor :=
  if i = 0 then 6 else if i = 1 then (if variant then 30 else 18) else 30
private theorem squares : ∀ variant i, values variant i * values variant i = 0 := by decide
private theorem residues : ∀ variant i, reduction (values variant i) = 2 := by decide
private abbrev basePoint := point (2 : Base) (by decide)
private abbrev factorPoint (v : Bool) (i : I) := point (values v i) (squares v i)

private theorem matches_base (v : Bool) (i : I) : factorPoint v i ≫ arrows I i = basePoint := by
  apply (cancel_mono (ι Base)).1
  rw [Category.assoc, map_ι, ← Category.assoc]
  apply ConcreteCategory.hom_ext
  intro u
  cases u
  change reduction ((factorPoint v i ≫ ι Factor) PUnit.unit) = (basePoint ≫ ι Base) PUnit.unit
  rw [point_coord, point_coord]
  exact residues v i

private def source (v : Bool) : T ⟶ Q I :=
  WidePullback.lift (arrows := arrows I) basePoint (factorPoint v) (matches_base v)

private def selection {J : Type} (u : J → I) : Q I ⟶ Q J :=
  WidePullback.lift (arrows := arrows J) (WidePullback.base (arrows I))
    (fun j ↦ WidePullback.π (arrows I) (u j)) (fun j ↦ WidePullback.π_arrow (arrows I) (u j))

private def readBase {J : Type} (path : T ⟶ Q J) : Base :=
  (path ≫ WidePullback.base (arrows J) ≫ ι Base) PUnit.unit
private def readFactor {J : Type} (path : T ⟶ Q J) (j : J) : Factor :=
  (path ≫ WidePullback.π (arrows J) j ≫ ι Factor) PUnit.unit

private theorem source_factor (v : Bool) (i : I) : readFactor (source v) i = values v i := by
  unfold readFactor source
  rw [WidePullback.lift_π_assoc, point_coord]

private theorem selected_factor {J : Type} (u : J → I) (v : Bool) (j : J) :
    readFactor (source v ≫ selection u) j = values v (u j) := by
  have h : selection u ≫ WidePullback.π (arrows J) j ≫ ι Factor =
      WidePullback.π (arrows I) (u j) ≫ ι Factor := WidePullback.lift_π_assoc _ _ _ _ j _
  unfold readFactor
  rw [Category.assoc, h]
  exact source_factor v (u j)

private theorem selected_base {J : Type} (u : J → I) (v : Bool) :
    readBase (source v ≫ selection u) = 2 := by
  have h : selection u ≫ WidePullback.base (arrows J) ≫ ι Base =
      WidePullback.base (arrows I) ≫ ι Base := WidePullback.lift_base_assoc _ _ _ _ _
  unfold readBase
  rw [Category.assoc, h, source, WidePullback.lift_base_assoc, point_coord]

private def repeated : Fin 4 → I := ![2, 0, 2, 0]

/-- The two repeated labels are read independently as 30 and 6, not as a common constant. -/
example (v : Bool) : readBase (source v ≫ selection repeated) = 2 ∧
    readFactor (source v ≫ selection repeated) 0 = 30 ∧
    readFactor (source v ≫ selection repeated) 1 = 6 ∧
    readFactor (source v ≫ selection repeated) 2 = 30 ∧
    readFactor (source v ≫ selection repeated) 3 = 6 := by
  simp only [selected_base, selected_factor]
  decide +revert

/-- A change from 18 to 30 in the omitted factor gives an actual collision. -/
example : source false PUnit.unit ≠ source true PUnit.unit ∧
    selection repeated (source false PUnit.unit) = selection repeated (source true PUnit.unit) := by
  constructor
  · intro h
    have read := congrArg (fun x : Q I ↦ ι Factor (WidePullback.π (arrows I) 1 x)) h
    change readFactor (source false) 1 = readFactor (source true) 1 at read
    rw [source_factor, source_factor] at read
    exact (by decide : (18 : Factor) ≠ 30) read
  · have equalPaths : source false ≫ selection repeated = source true ≫ selection repeated := by
      apply WidePullback.hom_ext (arrows (Fin 4))
      · intro j
        have h : selection repeated ≫ WidePullback.π (arrows (Fin 4)) j =
            WidePullback.π (arrows I) (repeated j) := WidePullback.lift_π _ _ _ _ j
        simp only [Category.assoc, h, source, WidePullback.lift_π]
        have hvalues : ∀ j, values false (repeated j) = values true (repeated j) := by decide
        have point_eq {a b : Factor} (hab : a = b) (ha : a * a = 0) (hb : b * b = 0) :
            point a ha = point b hb := by
          subst b
          rfl
        exact point_eq (hvalues j) _ _
      · have h : selection repeated ≫ WidePullback.base (arrows (Fin 4)) =
            WidePullback.base (arrows I) := WidePullback.lift_base _ _ _ _
        simp only [Category.assoc, h, source, WidePullback.lift_base]
    exact ConcreteCategory.congr_hom equalPaths PUnit.unit

private def fullWithRepeat : Fin 4 → I := ![2, 0, 2, 1]

example : Function.Injective (selection fullWithRepeat) := by
  apply (injective_diskWidePullbackSelect_iff fullWithRepeat (ringArrows I)).2
  intro _ i omitted
  have hits : ∀ i, ∃ j, fullWithRepeat j = i := by decide
  obtain ⟨j, hj⟩ := hits i
  exact (omitted j hj).elim

private def emptySelection (j : Fin 0) : I := j.elim0

example (v : Bool) : readBase (source v ≫ selection emptySelection) = 2 :=
  selected_base emptySelection v

end SquareZeroWideSelectionInjectiveTests
