/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackFactorSections
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.ZMod.Basic

/-!
# A wide disk section without factor sections

Over `ℤ/4ℤ`, the first source leg is the integer ring and the first target leg
is the base itself. The other leg is `ℤ × ℤ/4ℤ` on both sides, with the base
map through the integer projection. The missing square-zero base value `2`
obstructs a section on the first leg but does not occur in the full target.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped RingObj

namespace CategoryTheory.firstOrderInfinitesimals

/- The ring operations on a type are read as morphisms in the Cartesian category. -/
@[instance_reducible]
private def obstructionRingObj (X : Type) [Ring X] : RingObj (C := Type) X where
  zero := ↾fun _ ↦ 0
  add := ↾fun pair ↦ pair.1 + pair.2
  neg := ↾fun x ↦ -x
  one := ↾fun _ ↦ 1
  mul := ↾fun pair ↦ pair.1 * pair.2
  zero_add := by ext p; exact _root_.zero_add p.2
  add_zero := by ext p; exact _root_.add_zero p.1
  add_assoc := by ext p; exact _root_.add_assoc p.1.1 p.1.2 p.2
  left_neg := by ext x; exact neg_add_cancel x
  right_neg := by ext x; exact add_neg_cancel x
  add_comm := by ext p; exact _root_.add_comm p.2 p.1
  one_mul := by ext p; exact _root_.one_mul p.2
  mul_one := by ext p; exact _root_.mul_one p.1
  mul_assoc := by ext p; exact _root_.mul_assoc p.1.1 p.1.2 p.2
  mul_add := by ext p; exact _root_.mul_add p.1 p.2.1 p.2.2
  add_mul := by ext p; exact _root_.add_mul p.1.1 p.1.2 p.2

attribute [local instance] obstructionRingObj

local notation "D[" X "]" => firstOrderInfinitesimals X
local notation "disk[" h "]" => map (RingObjCat.Hom.hom h)

private abbrev A := ZMod 4
private abbrev Tail := ℤ × A
private abbrev reduction : ℤ →+* A := Int.castRingHom A
private abbrev tailBase := reduction.comp (RingHom.fst ℤ A)
private abbrev sourceRing :=
  (reduction.comp (RingHom.fst ℤ Tail)).eqLocus (tailBase.comp (RingHom.snd ℤ Tail))
private abbrev Src := ↥sourceRing
private abbrev obj (X : Type) [Ring X] : RingObjCat Type := RingObjCat.mk X

private def internal {X Y : Type} [Ring X] [Ring Y] (h : X →+* Y) : obj X ⟶ obj Y where
  hom := ↾h
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ h.map_zero
      one_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ h.map_one
      add_hom := ConcreteCategory.hom_ext _ _ fun x ↦ h.map_add x.1 x.2
      mul_hom := ConcreteCategory.hom_ext _ _ fun x ↦ h.map_mul x.1 x.2 }

private def R : Bool → RingObjCat Type
  | false => obj ℤ
  | true => obj Tail
private def S : Bool → RingObjCat Type
  | false => obj A
  | true => obj Tail
private def f : ∀ i, R i ⟶ obj A
  | false => internal reduction
  | true => internal (X := Tail) (Y := A) tailBase
private def g : ∀ i, S i ⟶ obj A
  | false => 𝟙 (obj A)
  | true => internal (X := Tail) (Y := A) tailBase
private def k : ∀ i, R i ⟶ S i
  | false => internal reduction
  | true => 𝟙 (obj Tail)

private abbrev m := internal (X := Src) (Y := Tail) ((RingHom.snd ℤ Tail).comp sourceRing.subtype)
private abbrev c := internal (X := Tail) (Y := A) tailBase
private abbrev b := m ≫ c
private def p : ∀ i, obj Src ⟶ R i
  | false => internal ((RingHom.fst ℤ Tail).comp sourceRing.subtype)
  | true => m
private def q : ∀ i, obj Tail ⟶ S i
  | false => c
  | true => 𝟙 (obj Tail)

private theorem hp (i : Bool) : (p i).hom ≫ (f i).hom = b.hom := by
  cases i
  · exact ConcreteCategory.hom_ext _ _ fun x ↦ x.property
  · rfl
private theorem hq (i : Bool) : (q i).hom ≫ (g i).hom = c.hom := by cases i <;> rfl
private theorem over (i : Bool) : k i ≫ g i = f i := by cases i <;> cat_disch
private theorem legs (i : Bool) : m ≫ q i = p i ≫ k i := by
  cases i
  · exact RingObjCat.hom_ext (hp false).symm
  · rfl

private def sourceLimit : IsLimit (WidePullbackCone.mk b.hom (fun i ↦ (p i).hom) hp) := by
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ ↾fun x ↦
    (⟨(s.π false x, s.π true x), ?_⟩ : Src)) ?_ ?_ ?_
  · have left := congrArg (fun h : s.pt ⟶ A ↦ h x) (s.condition false)
    have right := congrArg (fun h : s.pt ⟶ A ↦ h x) (s.condition true)
    exact left.trans right.symm
  · intro s
    exact s.condition true
  · intro s i
    cases i <;> rfl
  · intro s z _ hj
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Prod.ext (congrArg (fun h : s.pt ⟶ ℤ ↦ h x) (hj false))
      (congrArg (fun h : s.pt ⟶ Tail ↦ h x) (hj true))

private def targetLimit : IsLimit (WidePullbackCone.mk c.hom (fun i ↦ (q i).hom) hq) := by
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ s.π true) ?_ ?_ ?_
  · intro s
    exact s.condition true
  · intro s i
    cases i
    · have left : s.π true ≫ c.hom = s.base := s.condition true
      let leg : s.pt ⟶ A := s.π false
      have right : leg = s.base := (Category.comp_id leg).symm.trans (s.condition false)
      exact left.trans right.symm
    · exact Category.comp_id _
  · intro s z _ hj
    exact (Category.comp_id z).symm.trans (hj true)

private def chooseSource : Tail →+* Src :=
  ((RingHom.fst ℤ A).prod (RingHom.id Tail)).codRestrict sourceRing (fun _ ↦ rfl)
private abbrev sectionMap := map (internal chooseSource).hom
private theorem section_eq : sectionMap ≫ disk[m] = 𝟙 (D[Tail]) := by
  apply firstOrderInfinitesimals.hom_ext
  rw [Category.assoc, map_ι, map_ι_assoc, Category.id_comp]
  rfl
private theorem section_base : sectionMap ≫ disk[b] = disk[c] := by
  change sectionMap ≫ map (m.hom ≫ c.hom) = disk[c]
  rw [map_comp, ← Category.assoc, section_eq, Category.id_comp]

private def point {X : Type} [Ring X] (a : X) (h : a * a = 0) : PUnit ⟶ D[X] :=
  lift (↾fun _ ↦ a) (ConcreteCategory.hom_ext _ _ fun _ ↦ h)
@[reassoc]
private theorem pointCoord {X : Type} [Ring X] (a : X) (h : a * a = 0) :
    point a h ≫ ι X = (↾fun _ ↦ a) := lift_ι _ _
private abbrev two := point (2 : A) (by decide)

private theorem integer_disk_zero (x : D[ℤ]) : ι ℤ x = 0 :=
  mul_self_eq_zero.mp (ConcreteCategory.congr_hom (ι_mul_ι ℤ) x)
private theorem target_integer_zero (x : D[Tail]) : (ι Tail x).1 = 0 := by
  have sq : ι Tail x * ι Tail x = 0 := ConcreteCategory.congr_hom (ι_mul_ι Tail) x
  exact mul_self_eq_zero.mp (congrArg (fun z : Tail ↦ z.1) sq)

private theorem missingBase (x : D[Tail]) : disk[c] x ≠ disk[g false] (two PUnit.unit) := by
  intro h
  have hl : ι A (disk[c] x) = 0 := by
    have read := ConcreteCategory.congr_hom (map_ι c.hom) x
    change ι A (disk[c] x) = reduction (ι Tail x).1 at read
    rw [read, target_integer_zero, map_zero]
  have hr : ι A (disk[g false] (two PUnit.unit)) = 2 := by
    have read : two ≫ map (𝟙 A) ≫ ι A = (↾fun _ ↦ (2 : A)) := by
      rw [map_id, Category.id_comp, pointCoord]
    exact ConcreteCategory.congr_hom read PUnit.unit
  exact (by decide : (0 : A) ≠ 2) ((hl.symm.trans (congrArg (ι A) h)).trans hr)

private theorem noFactorSection :
    ¬ ∃ t : D[A] ⟶ D[ℤ], t ≫ disk[internal reduction] = 𝟙 (D[A]) := by
  rintro ⟨t, ht⟩
  have a := congrArg (fun h : D[A] ⟶ D[A] ↦ ι A (h (two PUnit.unit))) ht
  have left : ι A (disk[internal reduction] (t (two PUnit.unit))) = 0 := by
    have read := ConcreteCategory.congr_hom (map_ι (internal reduction).hom)
      (t (two PUnit.unit))
    change ι A (disk[internal reduction] (t (two PUnit.unit))) =
      reduction (ι ℤ (t (two PUnit.unit))) at read
    rw [read, integer_disk_zero, map_zero]
  have right : ι A (two PUnit.unit) = 2 :=
    ConcreteCategory.congr_hom (pointCoord (2 : A) (by decide)) PUnit.unit
  exact (by decide : (0 : A) ≠ 2) ((left.symm.trans a).trans right)

/-- For two actual wide pullback rings in `Type`, the induced disk map can have a
section over the base even though its first factor has no section. A base value
seen by the first target factor need not be seen by the full target disk. -/
theorem exists_wideDiskSection_withoutFactorSection :
    ∃ (B P Q : RingObjCat Type) (R S : Bool → RingObjCat Type)
      (f : ∀ i, R i ⟶ B) (g : ∀ i, S i ⟶ B) (k : ∀ i, R i ⟶ S i)
      (b : P ⟶ B) (c : Q ⟶ B) (p : ∀ i, P ⟶ R i) (q : ∀ i, Q ⟶ S i)
      (m : P ⟶ Q) (hp : ∀ i, (p i).hom ≫ (f i).hom = b.hom)
      (hq : ∀ i, (q i).hom ≫ (g i).hom = c.hom),
      Nonempty (IsLimit (WidePullbackCone.mk b.hom (fun i ↦ (p i).hom) hp)) ∧
      Nonempty (IsLimit (WidePullbackCone.mk c.hom (fun i ↦ (q i).hom) hq)) ∧
      (∀ i, k i ≫ g i = f i) ∧ m ≫ c = b ∧ (∀ i, m ≫ q i = p i ≫ k i) ∧
      (∃ s : D[Q.X] ⟶ D[P.X], s ≫ disk[m] = 𝟙 _ ∧ s ≫ disk[b] = disk[c]) ∧
      (∃ y : D[(S false).X], ∀ x : D[Q.X], disk[c] x ≠ disk[g false] y) ∧
      ¬ (∃ t : D[(S false).X] ⟶ D[(R false).X], t ≫ disk[k false] = 𝟙 _) :=
  ⟨obj A, obj Src, obj Tail, R, S, f, g, k, b, c, p, q, m, hp, hq, ⟨sourceLimit⟩,
    ⟨targetLimit⟩, over, rfl, legs, ⟨sectionMap, section_eq, section_base⟩,
    ⟨two PUnit.unit, missingBase⟩, noFactorSection⟩

end CategoryTheory.firstOrderInfinitesimals
