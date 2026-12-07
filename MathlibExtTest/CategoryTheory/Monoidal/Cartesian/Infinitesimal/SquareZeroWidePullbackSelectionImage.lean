/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackSelectionImage
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
Over `ZMod 4`, the fixed base point `2` admits the square-zero coordinates `6`, `18`,
and `30` in `ZMod 36`. In contrast, the surjective ring map `ℤ → ZMod 4` has no
square-zero preimage of `2`; omitting that factor does not remove this obstruction.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped AddMonObj RingObj

namespace SquareZeroWidePullbackSelectionImageTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev B := ZMod 4
private abbrev F := ZMod 36
private abbrev D (A : Type) [Ring A] := firstOrderInfinitesimals A
private abbrev T := 𝟙_ Type
private abbrev reduction : F →+* B := ZMod.castHom (by decide : 4 ∣ 36) B

private def internal {A A' : Type} [Ring A] [Ring A'] (f : A →+* A') :
    RingObjCat.mk A ⟶ RingObjCat.mk A' where
  hom := ↾fun x ↦ f x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_add x.1 x.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_mul x.1 x.2) }

private def disk {A : Type} [Ring A] (a : A) (ha : a * a = 0) : D A :=
  lift (T := T) (↾fun _ ↦ a) (ConcreteCategory.hom_ext _ _ (fun _ ↦ ha)) PUnit.unit

private theorem disk_coord {A : Type} [Ring A] (a : A) (ha : a * a = 0) :
    ι A (disk a ha) = a := by
  let f : T ⟶ A := ↾fun _ ↦ a
  have hf : f * f = 0 := ConcreteCategory.hom_ext _ _ (fun _ ↦ ha)
  exact ConcreteCategory.congr_hom (lift_ι f hf) PUnit.unit

private abbrev baseTwo : D B := disk (2 : B) (by decide)
private theorem baseTwo_coord : ι B baseTwo = 2 := disk_coord (2 : B) (by decide)

private abbrev red : F ⟶ B := (internal reduction).hom
private instance : IsRingHom red := (internal reduction).isRingHom

private theorem overTwo (x : F) (hx : x * x = 0) (hr : reduction x = 2) :
    map red (disk x hx) = baseTwo := by
  apply (mono_iff_injective (ι B)).mp inferInstance
  exact (ConcreteCategory.congr_hom (map_ι red) _).trans
    ((congrArg reduction (disk_coord x hx)).trans (hr.trans baseTwo_coord.symm))

private abbrev flatArrows (K : Type) (_ : K) := map red
private abbrev flatWide (K : Type) := widePullback (D B) (fun _ : K ↦ D F) (flatArrows K)

private def flatPoint {K : Type} (points : K → D F) (h : ∀ k, map red (points k) = baseTwo) :
    T ⟶ flatWide K :=
  WidePullback.lift (arrows := flatArrows K) (↾fun _ ↦ baseTwo) (fun k ↦ ↾fun _ ↦ points k)
    (fun k ↦ ConcreteCategory.hom_ext _ _ (fun _ ↦ h k))

private abbrev I := Fin 3
private abbrev J := Fin 4
private def select (j : J) : I := ![2, 0, 2, 0] j
private def value (i : I) : F := ![6, 18, 30] i
private theorem value_sq (i : I) : value i * value i = 0 := by fin_cases i <;> decide
private theorem value_red (i : I) : reduction (value i) = 2 := by fin_cases i <;> decide
private def source : T ⟶ flatWide I :=
  flatPoint (fun i ↦ disk (value i) (value_sq i)) (fun i ↦ overTwo _ _ (value_red i))

private def selectFlat {K : Type} (sel : K → I) : flatWide I ⟶ flatWide K :=
  WidePullback.lift (arrows := flatArrows K) (WidePullback.base (flatArrows I))
    (fun k ↦ WidePullback.π (flatArrows I) (sel k))
    (fun k ↦ WidePullback.π_arrow (flatArrows I) (sel k))

private theorem source_base : source ≫ WidePullback.base (flatArrows I) = (↾fun _ ↦ baseTwo) :=
  WidePullback.lift_base _ _ _ _
private theorem source_factor (i : I) :
    source ≫ WidePullback.π (flatArrows I) i = (↾fun _ ↦ disk (value i) (value_sq i)) :=
  WidePullback.lift_π _ _ _ _ i

private theorem selectedBase {K : Type} (sel : K → I) :
    ι B (WidePullback.base (flatArrows K) (selectFlat sel (source PUnit.unit))) = 2 := by
  have h : selectFlat sel ≫ WidePullback.base (flatArrows K) = WidePullback.base (flatArrows I) :=
    WidePullback.lift_base _ _ _ _
  exact (congrArg (ι B) ((ConcreteCategory.congr_hom h _).trans
    (ConcreteCategory.congr_hom source_base PUnit.unit))).trans baseTwo_coord

private theorem selectedFactor (j : J) :
    ι F (WidePullback.π (flatArrows J) j (selectFlat select (source PUnit.unit))) =
      value (select j) := by
  have h : selectFlat select ≫ WidePullback.π (flatArrows J) j =
      WidePullback.π (flatArrows I) (select j) := WidePullback.lift_π _ _ _ _ j
  exact (congrArg (ι F) ((ConcreteCategory.congr_hom h _).trans
    (ConcreteCategory.congr_hom (source_factor (select j)) PUnit.unit))).trans
      (disk_coord (value (select j)) (value_sq (select j)))

example : ι B (WidePullback.base (flatArrows J) (selectFlat select (source PUnit.unit))) = 2 ∧
    (fun j ↦ ι F (WidePullback.π (flatArrows J) j (selectFlat select (source PUnit.unit)))) =
      (![30, 6, 30, 6] : J → F) := by
  refine ⟨selectedBase select, ?_⟩
  funext j
  rw [selectedFactor]
  fin_cases j <;> decide

private def targetValue (j : J) : F := ![30, 6, 30, 6] j
private theorem targetValue_sq (j : J) : targetValue j * targetValue j = 0 := by
  fin_cases j <;> decide
private theorem targetValue_base (j : J) : reduction (targetValue j) = 2 := by
  fin_cases j <;> decide
private def positiveTarget : T ⟶ flatWide J :=
  flatPoint (fun j ↦ disk (targetValue j) (targetValue_sq j))
    (fun j ↦ overTwo _ _ (targetValue_base j))

example : positiveTarget PUnit.unit ∈ Set.range (selectFlat select) := by
  refine ⟨source PUnit.unit, ?_⟩
  have he : source ≫ selectFlat select = positiveTarget := by
    apply WidePullback.hom_ext (flatArrows J)
    · intro j
      have hf : selectFlat select ≫ WidePullback.π (flatArrows J) j =
          WidePullback.π (flatArrows I) (select j) := WidePullback.lift_π _ _ _ _ j
      have ht : positiveTarget ≫ WidePullback.π (flatArrows J) j =
          (↾fun _ ↦ disk (targetValue j) (targetValue_sq j)) := WidePullback.lift_π _ _ _ _ j
      rw [Category.assoc, hf, source_factor, ht]
      have hv : value (select j) = targetValue j := by fin_cases j <;> decide
      apply ConcreteCategory.hom_ext
      intro x
      apply (mono_iff_injective (ι F)).mp inferInstance
      exact (disk_coord _ (value_sq (select j))).trans
        (hv.trans (disk_coord _ (targetValue_sq j)).symm)
    · have hb : selectFlat select ≫ WidePullback.base (flatArrows J) =
          WidePullback.base (flatArrows I) := WidePullback.lift_base _ _ _ _
      have ht : positiveTarget ≫ WidePullback.base (flatArrows J) = (↾fun _ ↦ baseTwo) :=
        WidePullback.lift_base _ _ _ _
      rw [Category.assoc, hb, source_base, ht]
  exact ConcreteCategory.congr_hom he PUnit.unit

example : ι B (WidePullback.base (flatArrows Empty)
    (selectFlat (fun j : Empty ↦ j.elim) (source PUnit.unit))) = 2 := selectedBase _

private def mixedRing : Bool → Type
  | false => F
  | true => ℤ

private instance mixedRingInst : (label : Bool) → Ring (mixedRing label)
  | false => inferInstanceAs (Ring F)
  | true => inferInstanceAs (Ring ℤ)

private def mixedLeg : ∀ label, RingObjCat.mk (mixedRing label) ⟶ RingObjCat.mk B
  | false => internal reduction
  | true => internal (Int.castRingHom B)
private abbrev mixedArrows (label : Bool) := map (mixedLeg label).hom
private abbrev mixedWide := widePullback (D B) (fun label ↦ D (mixedRing label)) mixedArrows

-- The omitted map is surjective on carriers, not on the square-zero locus above `2`.
example : Function.Surjective ((mixedLeg true).hom : ℤ → B) := by
  change Function.Surjective (fun x : ℤ ↦ (x : B))
  exact ZMod.intCast_surjective

private def mixedSelect {K : Type} : mixedWide ⟶ flatWide K :=
  WidePullback.lift (arrows := flatArrows K) (WidePullback.base mixedArrows)
    (fun _ ↦ WidePullback.π mixedArrows false) (fun _ ↦ WidePullback.π_arrow mixedArrows false)

private def target {K : Type} : T ⟶ flatWide K :=
  flatPoint (fun _ ↦ disk (6 : F) (by decide)) (fun _ ↦ overTwo 6 (by decide) (by decide))

private theorem intDiskZero (x : D ℤ) : ι ℤ x = 0 := by
  have h : ι ℤ x * ι ℤ x = 0 := ConcreteCategory.congr_hom (ι_mul_ι ℤ) x
  exact (mul_eq_zero.mp h).elim id id

private theorem mixed_base_zero (x : mixedWide) : ι B (WidePullback.base mixedArrows x) = 0 := by
  have hp := ConcreteCategory.congr_hom (WidePullback.π_arrow mixedArrows true) x
  have hm := ConcreteCategory.congr_hom (map_ι (mixedLeg true).hom)
    (WidePullback.π mixedArrows true x)
  change ι B (mixedArrows true (WidePullback.π mixedArrows true x)) =
    ((ι ℤ (WidePullback.π mixedArrows true x) : ℤ) : B) at hm
  exact (congrArg (ι B) hp).symm.trans
    (hm.trans ((congrArg (fun n : ℤ ↦ (n : B)) (intDiskZero _)).trans Int.cast_zero))

private theorem obstructed (K : Type) :
    target (K := K) PUnit.unit ∉ Set.range (mixedSelect (K := K)) := by
  rintro ⟨x, hx⟩
  have ht : ι B (WidePullback.base (flatArrows K) (target PUnit.unit)) = 2 := by
    have h : target ≫ WidePullback.base (flatArrows K) = (↾fun _ ↦ baseTwo) :=
      WidePullback.lift_base _ _ _ _
    exact (congrArg (ι B) (ConcreteCategory.congr_hom h PUnit.unit)).trans baseTwo_coord
  have hb : mixedSelect ≫ WidePullback.base (flatArrows K) = WidePullback.base mixedArrows :=
    WidePullback.lift_base _ _ _ _
  have hz := (congrArg (ι B) (ConcreteCategory.congr_hom hb x)).trans (mixed_base_zero x)
  exact (by decide : (2 : B) ≠ 0)
    (ht.symm.trans ((congrArg (fun y ↦ ι B (WidePullback.base (flatArrows K) y)) hx).symm.trans hz))

example : target (K := Bool) PUnit.unit ∉ Set.range (mixedSelect (K := Bool)) := obstructed Bool
example : target (K := Empty) PUnit.unit ∉ Set.range (mixedSelect (K := Empty)) := obstructed Empty

end SquareZeroWidePullbackSelectionImageTest
