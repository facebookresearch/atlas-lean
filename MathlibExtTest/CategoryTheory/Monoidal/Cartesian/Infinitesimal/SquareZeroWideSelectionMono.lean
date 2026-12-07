/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideSelectionMono
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
The Boolean stage has base values `0` and `2`. Repeated selection of the first factor
forgets a difference in the second. In the identity cospan even the empty selection
is monic, since the retained base determines the omitted factor.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroWideSelectionMonoTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev Base := ZMod 4
private abbrev Factor := ZMod 36
private abbrev D (A : Type) [Ring A] := firstOrderInfinitesimals A
private abbrev reduction : Factor →+* Base := ZMod.castHom (by decide : 4 ∣ 36) Base

private def reduce : RingObjCat.mk Factor ⟶ RingObjCat.mk Base where
  hom := ↾fun value ↦ reduction value
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ reduction.map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ reduction.map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun values ↦ reduction.map_add values.1 values.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun values ↦ reduction.map_mul values.1 values.2) }

private abbrev arrows (L : Type) (_ : L) := map reduce.hom
private abbrev Q (L : Type) := widePullback (D Base) (fun _ : L ↦ D Factor) (arrows L)

private def diskPoint {A : Type} [Ring A] (value : Bool → A) (square : ∀ b, value b * value b = 0) :
    Bool ⟶ D A := lift (↾value) (ConcreteCategory.hom_ext _ _ square)
private theorem diskPoint_coord {A : Type} [Ring A] (value : Bool → A)
    (square : ∀ b, value b * value b = 0) : diskPoint value square ≫ ι A = ↾value := by
  unfold diskPoint
  rw [lift_ι]

private def baseValue (atTrue : Bool) : Base := if atTrue then 2 else 0
private def value (variant index stage : Bool) : Factor :=
  if stage then (if index then (if variant then 30 else 18) else 6) else 0
private theorem baseSquare : ∀ stage, baseValue stage * baseValue stage = 0 := by decide
private theorem square : ∀ v i b, value v i b * value v i b = 0 := by decide
private theorem reduces : ∀ v i b, reduction (value v i b) = baseValue b := by decide
private abbrev basePoint := diskPoint baseValue baseSquare
private abbrev factorPoint (v i : Bool) := diskPoint (value v i) (square v i)

private theorem compatible (v i : Bool) : factorPoint v i ≫ arrows Bool i = basePoint := by
  apply firstOrderInfinitesimals.hom_ext
  rw [Category.assoc, map_ι, ← Category.assoc, diskPoint_coord, diskPoint_coord]
  exact ConcreteCategory.hom_ext _ _ (reduces v i)

private def source (v : Bool) : Bool ⟶ Q Bool :=
  WidePullback.lift basePoint (factorPoint v) (compatible v)
private abbrev repeated (_ : Fin 2) : Bool := false
private def selector : Q Bool ⟶ Q (Fin 2) :=
  WidePullback.lift (WidePullback.base (arrows Bool))
    (fun j ↦ WidePullback.π (arrows Bool) (repeated j))
    (fun j ↦ WidePullback.π_arrow (arrows Bool) (repeated j))

private theorem source_read (v i : Bool) : source v ≫ WidePullback.π (arrows Bool) i ≫ ι Factor =
    ↾(value v i) := by
  rw [source, WidePullback.lift_π_assoc, diskPoint_coord]

private theorem selector_leg (j : Fin 2) : selector ≫ WidePullback.π (arrows (Fin 2)) j =
    WidePullback.π (arrows Bool) false := WidePullback.lift_π _ _ _ _ j
private theorem selector_base : selector ≫ WidePullback.base (arrows (Fin 2)) =
    WidePullback.base (arrows Bool) := WidePullback.lift_base _ _ _ _

example : (source false ≫ WidePullback.π (arrows Bool) true ≫ ι Factor) true = 18 ∧
    (source true ≫ WidePullback.π (arrows Bool) true ≫ ι Factor) true = 30 := by
  rw [source_read, source_read]
  exact ⟨rfl, rfl⟩

private theorem distinct : source false ≠ source true := by
  intro h
  have read := congrArg (fun k : Bool ⟶ Q Bool ↦
    (k ≫ WidePullback.π (arrows Bool) true ≫ ι Factor) true) h
  change (source false ≫ WidePullback.π (arrows Bool) true ≫ ι Factor) true =
    (source true ≫ WidePullback.π (arrows Bool) true ≫ ι Factor) true at read
  rw [source_read, source_read] at read
  exact (by decide : (18 : Factor) ≠ 30) read

private theorem collision : source false ≫ selector = source true ≫ selector := by
  apply WidePullback.hom_ext (arrows (Fin 2))
  · intro j
    rw [Category.assoc, Category.assoc, selector_leg, source, source,
      WidePullback.lift_π, WidePullback.lift_π]
    rfl
  · rw [Category.assoc, Category.assoc, selector_base, source, source,
      WidePullback.lift_base, WidePullback.lift_base]

example : ¬ Mono selector := by
  intro mono
  let : Mono selector := mono
  exact distinct ((cancel_mono selector).mp collision)

example (v : Bool) : (source v ≫ selector ≫ WidePullback.base (arrows (Fin 2)) ≫ ι Base) true = 2 ∧
    (source v ≫ selector ≫ WidePullback.base (arrows (Fin 2)) ≫ ι Base) false = 0 := by
  have h := congrArg (· ≫ ι Base) selector_base
  simp only [Category.assoc] at h
  rw [h, source, WidePullback.lift_base_assoc, diskPoint_coord]
  exact ⟨rfl, rfl⟩

private abbrev identities (L : Type) (_ : L) := map (𝟙 Base)
private abbrev identityWide (L : Type) := widePullback (D Base) (fun _ : L ↦ D Base) (identities L)
private abbrev emptyLabel (j : Fin 0) : Unit := j.elim0
private def emptySelector : identityWide Unit ⟶ identityWide (Fin 0) :=
  WidePullback.lift (WidePullback.base (identities Unit))
    (fun j ↦ WidePullback.π (identities Unit) (emptyLabel j))
    (fun j ↦ WidePullback.π_arrow (identities Unit) (emptyLabel j))
private theorem retained_base : emptySelector ≫ WidePullback.base (identities (Fin 0)) =
    WidePullback.base (identities Unit) := WidePullback.lift_base _ _ _ _

private def identitySource : Bool ⟶ identityWide Unit :=
  WidePullback.lift basePoint (fun _ ↦ basePoint) (fun _ ↦ by
    rw [identities, map_id, Category.comp_id])

example :
    (identitySource ≫ emptySelector ≫ WidePullback.base (identities (Fin 0)) ≫ ι Base) true = 2 ∧
    (identitySource ≫ emptySelector ≫ WidePullback.base (identities (Fin 0)) ≫ ι Base) false =
      0 := by
  have h := congrArg (· ≫ ι Base) retained_base
  simp only [Category.assoc] at h
  rw [h, identitySource, WidePullback.lift_base_assoc, diskPoint_coord]
  exact ⟨rfl, rfl⟩

example : Mono emptySelector := by
  constructor
  intro T p q h
  have same := congrArg (· ≫ WidePullback.base (identities (Fin 0))) h
  simp only [Category.assoc, retained_base] at same
  apply WidePullback.hom_ext (identities Unit)
  · intro i
    have hleg : WidePullback.π (identities Unit) i = WidePullback.base (identities Unit) := by
      have comm := WidePullback.π_arrow (identities Unit) i
      rw [identities, map_id, Category.comp_id] at comm
      exact comm
    rw [hleg]
    exact same
  · exact same

example : Mono emptySelector := by
  apply (mono_diskWidePullbackSelect_iff emptyLabel (fun _ ↦ 𝟙 Base)).2
  intro T p i _
  refine ⟨fun x y ↦ Subtype.ext ?_⟩
  have identity (r : T ⟶ D Base) : r ≫ map (𝟙 Base) = r :=
    (congrArg (r ≫ ·) (map_id (R := Base))).trans (Category.comp_id r)
  exact ((identity x.val).symm.trans (x.property.trans y.property.symm)).trans (identity y.val)

end SquareZeroWideSelectionMonoTest
