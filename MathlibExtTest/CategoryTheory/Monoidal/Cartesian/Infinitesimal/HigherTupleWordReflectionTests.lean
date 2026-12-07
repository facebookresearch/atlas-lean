/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWordReflection
import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.DualNumber
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-! The dual-number projection over a field reflects the first-order word equations.
Over `ZMod 4` two square-zero lifts can instead have a nonzero mixed product, even
though all target words vanish. A reduced factor discarded by a product projection
can itself supply a nonzero idempotent above the zero tuple. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace HigherTupleWordReflectionTests

open higherInfinitesimalsTuple

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev P := 𝟙_ Type
private abbrev ring (A : Type) [CommRing A] := CommRingObjCat.mk A
private abbrev dual (A : Type) [CommRing A] := CommRingObjCat.mk (dualNumberObj A)
private abbrev locus (A : Type) [CommRingObj A] := higherInfinitesimalsTuple A 1 2

local notation "inc[" A "]" =>
  (polynomialLocus.ι A (Int.castRingHom (𝟙_ Type ⟶ A)) (higherInfinitesimalEquations 1 2) :
    locus A ⟶ ∏ᶜ fun _ : Fin 2 ↦ A)

local notation "powmap[" f "]" => Limits.Pi.map (fun _ : Fin 2 ↦ CommRingObjCat.Hom.hom f)

private def aug (A : Type) [CommRing A] : dual A ⟶ ring A := ⟨dualNumberObj.fstHom A⟩

private theorem aug_nonmono (A : Type) [CommRing A] [Nontrivial A] : ¬ Mono (aug A).hom := by
  intro h
  have inj := (mono_iff_injective (aug A).hom).1 h
  have he := inj (a₁ := ((0, 0) : A × A)) (a₂ := ((0, 1) : A × A)) rfl
  exact zero_ne_one (congrArg Prod.snd he)

private theorem aug_reflects_words (X : Type) (x : Fin 2 → (X ⟶ dualNumberObj (ZMod 3)))
    (h : ∀ w : Fin 2 → Fin 2, (∏ j, x (w j) ≫ (aug (ZMod 3)).hom) = 0)
    (w : Fin 2 → Fin 2) : (∏ j, x (w j)) = 0 := by
  have body (i : Fin 2) : x i ≫ dualNumberObj.fstHom (ZMod 3) = 0 := by
    apply ConcreteCategory.hom_ext
    intro t
    have he := h (fun _ ↦ i)
    rw [Fin.prod_univ_two] at he
    have hp := ConcreteCategory.congr_hom he t
    change ((x i t).1 : ZMod 3) * (x i t).1 = 0 at hp
    change (x i t).1 = (0 : ZMod 3)
    have hz : ∀ a : ZMod 3, a * a = 0 → a = 0 := by decide
    exact hz _ hp
  have reconstruct (i : Fin 2) :
      x i = dualNumberObj.mk 0 (x i ≫ dualNumberObj.sndHom (ZMod 3)) := by
    exact (dualNumberObj.mk_fstHom_sndHom (x i)).symm.trans
      (congrArg (fun a ↦ dualNumberObj.mk a (x i ≫ dualNumberObj.sndHom (ZMod 3))) (body i))
  rw [Fin.prod_univ_two, reconstruct (w 0), reconstruct (w 1), dualNumberObj.mk_mul_mk]
  simp only [mul_zero, zero_mul, add_zero, ← dualNumberObj.zero_eq_mk]

example : ¬ Mono (aug (ZMod 3)).hom := aug_nonmono (ZMod 3)

example : IsPullback (map 1 2 (aug (ZMod 3))) (inc[dualNumberObj (ZMod 3)])
    (inc[(ZMod 3 : Type)]) (powmap[aug (ZMod 3)]) :=
  (isPullback_map_iff_reflects_words 1 2 (aug (ZMod 3))).2 aug_reflects_words

private def zeroEntries (A : Type) [CommRing A] (_ : Fin 2) : P ⟶ A := 0
private def zeroPoint (A : Type) [CommRing A] : P ⟶ locus A :=
  lift A 1 2 (zeroEntries A) fun w ↦ by rw [Fin.prod_univ_two]; exact zero_mul _

private def good (i : Fin 2) : P ⟶ dualNumberObj (ZMod 3) :=
  dualNumberObj.mk 0 (↾fun _ ↦ if i = 0 then 1 else 2)

private def goodLift : P ⟶ locus (dualNumberObj (ZMod 3)) :=
  lift _ 1 2 good fun w ↦ by
    rw [Fin.prod_univ_two, good, good, dualNumberObj.mk_mul_mk]
    simp only [mul_zero, zero_mul, add_zero, ← dualNumberObj.zero_eq_mk]

example : goodLift ≫ inc[dualNumberObj (ZMod 3)] = Pi.lift good := by
  apply Pi.hom_ext
  intro i
  exact (Category.assoc goodLift (inc[dualNumberObj (ZMod 3)]) (Pi.π _ i)).trans
    ((lift_coord _ 1 2 good _ i).trans (Pi.lift_comp_π good i).symm)

example : goodLift ≫ map 1 2 (aug (ZMod 3)) = zeroPoint (ZMod 3) := by
  apply hom_ext (ZMod 3) 1 2
  intro i
  rw [Category.assoc, map_coord, ← Category.assoc]
  change (goodLift ≫ coord (dualNumberObj (ZMod 3)) 1 2 i) ≫
    dualNumberObj.fstHom (ZMod 3) = zeroPoint (ZMod 3) ≫ coord (ZMod 3) 1 2 i
  unfold goodLift zeroPoint
  rw [lift_coord, lift_coord, good, dualNumberObj.mk_fstHom]
  rfl

private def readGood (i : Fin 2) : ZMod 3 × ZMod 3 :=
  (goodLift ≫ coord (dualNumberObj (ZMod 3)) 1 2 i) PUnit.unit

example : readGood 0 = (0, 1) ∧ readGood 1 = (0, 2) := by
  unfold readGood goodLift
  rw [lift_coord, lift_coord]
  exact ⟨rfl, rfl⟩

private abbrev A := ZMod 4
private def badValue (i : Fin 2) : A × A := if i = 0 then (2, 0) else (0, 1)
private def bad (i : Fin 2) : P ⟶ dualNumberObj A := ↾fun _ ↦ badValue i
private def target (i : Fin 2) : P ⟶ A := ↾fun _ ↦ if i = 0 then 2 else 0

private theorem labels (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide

private theorem targetWords (w : Fin 2 → Fin 2) : (∏ j, target (w j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  rw [Fin.prod_univ_two]
  change (if w 0 = 0 then (2 : A) else 0) * (if w 1 = 0 then 2 else 0) = 0
  rcases labels (w 0) with h₀ | h₀ <;> rcases labels (w 1) with h₁ | h₁ <;>
    rw [h₀, h₁] <;> decide

private def targetPoint : P ⟶ locus A := lift A 1 2 target targetWords

example : (targetPoint ≫ coord A 1 2 0) PUnit.unit = 2 ∧
    (targetPoint ≫ coord A 1 2 1) PUnit.unit = 0 := by
  unfold targetPoint
  rw [lift_coord, lift_coord]
  exact ⟨rfl, rfl⟩

private theorem badCompatible : targetPoint ≫ inc[A] = Pi.lift bad ≫ powmap[aug A] := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc]
  change targetPoint ≫ coord A 1 2 i = bad i ≫ (aug A).hom
  rw [targetPoint, lift_coord]
  rcases labels i with rfl | rfl <;> rfl

example : bad 0 PUnit.unit = ((2, 0) : A × A) ∧ bad 1 PUnit.unit = (0, 1) := ⟨rfl, rfl⟩

example : (bad 0 * bad 0) PUnit.unit = ((0, 0) : A × A) ∧
    (bad 1 * bad 1) PUnit.unit = (0, 0) := ⟨rfl, rfl⟩

private theorem badMixed : ((bad 0 * bad 1) ≫ dualNumberObj.sndHom A) PUnit.unit = 2 := by
  rfl

example : ¬ Mono (aug A).hom := by
  intro h
  have e := (mono_iff_injective (aug A).hom).1 h
    (a₁ := ((0, 0) : A × A)) (a₂ := ((0, 1) : A × A)) rfl
  exact (by decide : (0 : A) ≠ 1) (congrArg Prod.snd e)

private theorem noBadLift : ¬ ∃ p : P ⟶ locus (dualNumberObj A),
    p ≫ inc[dualNumberObj A] = Pi.lift bad := by
  rintro ⟨p, hp⟩
  have hcoord (i : Fin 2) : p ≫ coord (dualNumberObj A) 1 2 i = bad i := by
    change p ≫ inc[dualNumberObj A] ≫ Pi.π _ i = _
    exact (Category.assoc p (inc[dualNumberObj A]) (Pi.π _ i)).symm.trans
      ((congrArg (fun q ↦ q ≫ Pi.π _ i) hp).trans (Pi.lift_comp_π bad i))
  have e := prod_coord (dualNumberObj A) 1 2 p (fun j : Fin 2 ↦ j)
  rw [Fin.prod_univ_two, hcoord, hcoord] at e
  have z := congrArg (fun f : P ⟶ dualNumberObj A ↦
    (f ≫ dualNumberObj.sndHom A) PUnit.unit) e
  exact (by decide : (2 : A) ≠ 0) (badMixed.symm.trans z)

example : ¬ IsPullback (map 1 2 (aug A)) (inc[dualNumberObj A]) (inc[A]) (powmap[aug A]) := by
  intro h
  exact noBadLift ⟨h.lift targetPoint (Pi.lift bad) badCompatible, h.lift_snd _ _ _⟩

private abbrev B := ZMod 4 × ZMod 3
private def dropReduced : ring B ⟶ ring A where
  hom := ↾Prod.fst
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      one_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      add_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      mul_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }

private def idempotentEntries (_ : Fin 2) : P ⟶ B := ↾fun _ ↦ (0, 1)

example : ¬ Mono dropReduced.hom := by
  intro h
  have e := (mono_iff_injective dropReduced.hom).1 h
    (a₁ := ((0, 0) : B)) (a₂ := ((0, 1) : B)) rfl
  exact (by decide : (0 : ZMod 3) ≠ 1) (congrArg Prod.snd e)

example : ¬ IsPullback (map 1 2 dropReduced) (inc[B]) (inc[A]) (powmap[dropReduced]) := by
  intro h
  have compatible : zeroPoint A ≫ inc[A] = Pi.lift idempotentEntries ≫ powmap[dropReduced] := by
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc]
    change zeroPoint A ≫ coord A 1 2 i = idempotentEntries i ≫ dropReduced.hom
    rw [zeroPoint, lift_coord]
    rfl
  let p := h.lift (zeroPoint A) (Pi.lift idempotentEntries) compatible
  have hcoord (i : Fin 2) : p ≫ coord B 1 2 i = idempotentEntries i := by
    change p ≫ inc[B] ≫ Pi.π _ i = _
    exact (Category.assoc p (inc[B]) (Pi.π _ i)).symm.trans
      ((congrArg (fun q ↦ q ≫ Pi.π _ i) (h.lift_snd _ _ compatible)).trans
        (Pi.lift_comp_π idempotentEntries i))
  have e := prod_coord B 1 2 p (fun _ ↦ 0)
  rw [Fin.prod_univ_two, hcoord] at e
  have z := ConcreteCategory.congr_hom e PUnit.unit
  exact (by decide : (1 : ZMod 3) ≠ 0) (congrArg Prod.snd z)

-- At order zero a nonzero epsilon already violates the length-one word over the zero target.
local notation "incZero[" V "]" =>
  (polynomialLocus.ι V (Int.castRingHom (𝟙_ Type ⟶ V)) (higherInfinitesimalEquations 0 1) :
    higherInfinitesimalsTuple V 0 1 ⟶ ∏ᶜ fun _ : Fin 1 ↦ V)

example : ¬ IsPullback (map 0 1 (aug A)) (incZero[dualNumberObj A]) (incZero[A])
    (Limits.Pi.map fun _ : Fin 1 ↦ (aug A).hom) := by
  intro h
  let x : Fin 1 → (P ⟶ dualNumberObj A) := fun _ ↦ dualNumberObj.eps A
  let y := lift A 0 1 (fun _ ↦ (0 : P ⟶ A)) fun w ↦ by rw [Fin.prod_univ_one]
  have compatible : y ≫ incZero[A] = Pi.lift x ≫ Limits.Pi.map (fun _ : Fin 1 ↦ (aug A).hom) := by
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc]
    change y ≫ coord A 0 1 i = x i ≫ (aug A).hom
    rw [show y ≫ coord A 0 1 i = 0 from lift_coord A 0 1 _ _ i]
    change 0 = dualNumberObj.eps A ≫ dualNumberObj.fstHom A
    rfl
  let m := h.lift y (Pi.lift x) compatible
  have eq : m ≫ coord (dualNumberObj A) 0 1 0 = dualNumberObj.eps A := by
    change m ≫ incZero[dualNumberObj A] ≫ Pi.π _ 0 = _
    exact (Category.assoc m (incZero[dualNumberObj A]) (Pi.π _ 0)).symm.trans
      ((congrArg (fun q ↦ q ≫ Pi.π _ 0) (h.lift_snd _ _ compatible)).trans (Pi.lift_comp_π x 0))
  rw [higherInfinitesimalsTuple.zero_coord, AddMonObj.comp_zero] at eq
  have diff := congrArg (fun p : P ⟶ dualNumberObj A ↦
    (p ≫ dualNumberObj.sndHom A) PUnit.unit) eq
  exact (by decide : (0 : A) ≠ 1) diff

end HigherTupleWordReflectionTests
