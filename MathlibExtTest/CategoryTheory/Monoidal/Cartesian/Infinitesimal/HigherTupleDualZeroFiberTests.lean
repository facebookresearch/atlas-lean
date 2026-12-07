/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualZeroFiber
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.ZMod.Basic

/-! A change of coefficients modulo eight preserves unequal epsilon coordinates and
kills the scalar part under augmentation. The same map identifies two distinct lifts. -/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped CommRingObj RingObj

namespace HigherTupleDualZeroFiberTests

open higherInfinitesimalsTuple

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := CommRingObjCat.mk (ZMod 16 : Type)
private abbrev S := CommRingObjCat.mk (ZMod 8 : Type)
private abbrev U := CommRingObjCat.mk (ZMod 8 × ZMod 8 : Type)

private def asInternal {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    CommRingObjCat.mk A ⟶ CommRingObjCat.mk B where
  hom := ↾fun x ↦ f x
  isRingHom :=
    { zero_hom := by apply ConcreteCategory.hom_ext; exact fun _ ↦ f.map_zero
      one_hom := by apply ConcreteCategory.hom_ext; exact fun _ ↦ f.map_one
      add_hom := by apply ConcreteCategory.hom_ext; exact fun p ↦ f.map_add p.1 p.2
      mul_hom := by apply ConcreteCategory.hom_ext; exact fun p ↦ f.map_mul p.1 p.2 }

private def reduce : R ⟶ S := asInternal (ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8))

private def diagonal : S ⟶ U := asInternal ((RingHom.id (ZMod 8)).prod (RingHom.id (ZMod 8)))

private abbrev D (A : Type) [CommRing A] := higherInfinitesimalsTuple (dualNumberObj A) 2 2
private abbrev P := 𝟙_ Type

private def entries {A : Type} [CommRing A] (v : Fin 2 → A) (i : Fin 2) :
    P ⟶ dualNumberObj A := dualNumberObj.mk 0 (↾fun _ ↦ v i)

private theorem word_zero {A : Type} [CommRing A] (v : Fin 2 → A) (w : Fin 3 → Fin 2) :
    (∏ i, entries v (w i)) = 0 := by
  rw [Fin.prod_univ_three, entries, entries, dualNumberObj.mk_mul_mk]
  simp only [mul_zero, zero_mul, add_zero, ← dualNumberObj.zero_eq_mk]

private def atEps {A : Type} [CommRing A] (v : Fin 2 → A) : P ⟶ D A :=
  lift (dualNumberObj A) 2 2 (entries v) (word_zero v)

private def coeffs {A : Type} [CommRing A] (p : P ⟶ D A) (i : Fin 2) : A × A :=
  ((p ≫ coord (dualNumberObj A) 2 2 i ≫ dualNumberObj.fstHom A) PUnit.unit,
    (p ≫ coord (dualNumberObj A) 2 2 i ≫ dualNumberObj.sndHom A) PUnit.unit)

private theorem read_eps {A : Type} [CommRing A] (v : Fin 2 → A) (i : Fin 2) :
    coeffs (atEps v) i = (0, v i) := by
  unfold coeffs atEps
  simp only [lift_coord_assoc, entries, dualNumberObj.mk_fstHom,
    dualNumberObj.mk_sndHom]
  rfl

private def values (t : ZMod 16) (i : Fin 2) : ZMod 16 := if i = 0 then t else 11
private abbrev src := atEps (values 5)
private abbrev changed := src ≫ map 2 2 (dualCoefficientMap reduce)
private def augS : CommRingObjCat.mk (dualNumberObj S.X) ⟶ S := ⟨dualNumberObj.fstHom S.X⟩
private abbrev reducedAug := changed ≫ map 2 2 augS

private theorem mappedCoord {A B : CommRingObjCat Type} (f : A ⟶ B)
    (p : P ⟶ higherInfinitesimalsTuple (dualNumberObj A.X) 2 2) (i : Fin 2) :
    (p ≫ map 2 2 (dualCoefficientMap f)) ≫ coord (dualNumberObj B.X) 2 2 i =
      p ≫ coord (dualNumberObj A.X) 2 2 i ≫ (dualCoefficientMap f).hom :=
  (Category.assoc _ _ _).trans (congrArg (p ≫ ·) (map_coord 2 2 (dualCoefficientMap f) i))

private theorem mappedEpsCoord (v : Fin 2 → ZMod 16) (i : Fin 2) :
    (atEps v ≫ map 2 2 (dualCoefficientMap reduce)) ≫ coord (dualNumberObj S.X) 2 2 i =
      entries v i ≫ (dualCoefficientMap reduce).hom :=
  (mappedCoord reduce (atEps v) i).trans (lift_coord_assoc _ _ _ _ _ _ _)

private theorem read_changed (i : Fin 2) : coeffs changed i =
    (0, ((values 5 i).val : ZMod 8)) := by
  unfold coeffs
  rw [← Category.assoc, ← Category.assoc, mappedEpsCoord]
  rfl

example : coeffs src 0 = (0, 5) ∧ coeffs src 1 = (0, 11) := by
  exact ⟨read_eps _ _, read_eps _ _⟩

example : coeffs changed 0 = (0, 5) ∧ coeffs changed 1 = (0, 3) := by
  rw [read_changed, read_changed]
  exact ⟨rfl, rfl⟩

example (i : Fin 2) : (reducedAug ≫ coord S.X 2 2 i) PUnit.unit = (0 : ZMod 8) := by
  have e := map_coord 2 2 augS i
  change (changed ≫ map 2 2 augS ≫ coord S.X 2 2 i) PUnit.unit = _
  rw [e]
  exact congrArg Prod.fst (read_changed i)

example : src ≠ atEps (values 13) := by
  intro h
  have e := congrArg (fun p ↦ (coeffs p 0).2) h
  change (coeffs src 0).2 = (coeffs (atEps (values 13)) 0).2 at e
  rw [read_eps, read_eps] at e
  exact (by decide : (5 : ZMod 16) ≠ 13) e

example : src ≫ map 2 2 (dualCoefficientMap reduce) =
    atEps (values 13) ≫ map 2 2 (dualCoefficientMap reduce) := by
  apply hom_ext (dualNumberObj S.X) 2 2
  intro i
  rw [mappedEpsCoord, mappedEpsCoord]
  apply ConcreteCategory.hom_ext
  intro p
  change PUnit at p
  cases p
  fin_cases i
  · change ((0, ((5 : ℕ) : ZMod 8)) : ZMod 8 × ZMod 8) = (0, ((13 : ℕ) : ZMod 8))
    decide
  · rfl

private def targetValues (i : Fin 2) : ZMod 8 × ZMod 8 :=
  if i = 0 then (1, 2) else (3, 5)

example (p : P ⟶ D (ZMod 8)) :
    p ≫ map 2 2 (dualCoefficientMap diagonal) ≠ atEps targetValues := by
  intro e
  have h := congrArg (fun q : P ⟶ D (ZMod 8 × ZMod 8) ↦
    (q ≫ coord (dualNumberObj U.X) 2 2 0 ≫ dualNumberObj.sndHom U.X) PUnit.unit) e
  change (((p ≫ map 2 2 (dualCoefficientMap diagonal)) ≫
      coord (dualNumberObj U.X) 2 2 0) ≫ dualNumberObj.sndHom U.X) PUnit.unit = _ at h
  rw [mappedCoord diagonal p 0] at h
  have hright : (coeffs (atEps targetValues) 0).2 = ((1, 2) : ZMod 8 × ZMod 8) :=
    congrArg Prod.snd (read_eps targetValues 0)
  let b : ZMod 8 := (p ≫ coord (dualNumberObj S.X) 2 2 0 ≫
    dualNumberObj.sndHom S.X) PUnit.unit
  have hh : (b, b) = ((1, 2) : ZMod 8 × ZMod 8) := h.trans hright
  exact (by decide : (1 : ZMod 8) ≠ 2) ((congrArg Prod.fst hh).symm.trans (congrArg Prod.snd hh))

private def augR : CommRingObjCat.mk (dualNumberObj R.X) ⟶ R := ⟨dualNumberObj.fstHom R.X⟩
private def zeroR : P ⟶ higherInfinitesimalsTuple R.X 2 2 :=
  lift R.X 2 2 (fun _ ↦ 0) fun w ↦ by rw [Fin.prod_univ_succ]; exact zero_mul _

private theorem srcAug_eq : src ≫ map 2 2 augR = zeroR := by
  apply hom_ext R.X 2 2
  intro i
  rw [Category.assoc, map_coord, ← Category.assoc]
  change (atEps (values 5) ≫ coord (dualNumberObj R.X) 2 2 i) ≫
    dualNumberObj.fstHom R.X = _
  unfold atEps zeroR
  rw [lift_coord, lift_coord, entries, dualNumberObj.mk_fstHom]

private def srcFiber : DualZeroFiber R 2 2 := by
  unfold DualZeroFiber
  refine ⟨src PUnit.unit, ?_⟩
  change (src ≫ map 2 2 augR) PUnit.unit = zeroR PUnit.unit
  exact ConcreteCategory.congr_hom srcAug_eq PUnit.unit

example : dualZeroFiberEquiv R 1 2 srcFiber 0 = 5 ∧ dualZeroFiberEquiv R 1 2 srcFiber 1 = 11 := by
  change (coeffs src 0).2 = 5 ∧ (coeffs src 1).2 = 11
  exact ⟨congrArg Prod.snd (read_eps _ _), congrArg Prod.snd (read_eps _ _)⟩

example : (dualZeroFiberMap 2 2 reduce srcFiber).1 = changed PUnit.unit := rfl

example : ((dualZeroFiberEquiv R 1 2).symm (values 7)).1 = atEps (values 7) PUnit.unit := rfl

example : Function.Injective (dualZeroFiberMap 2 2 diagonal) :=
  (dualZeroFiberMap_injective_iff 1 2 diagonal).2 (fun _ _ h ↦ congrArg Prod.fst h)

example : ¬ Function.Injective (dualZeroFiberMap 2 2 reduce) := by
  intro h
  have eq := (dualZeroFiberMap_injective_iff 1 2 reduce).1 h (a₁ := 5) (a₂ := 13) rfl
  exact (by decide : (5 : ZMod 16) ≠ 13) eq

end HigherTupleDualZeroFiberTests
