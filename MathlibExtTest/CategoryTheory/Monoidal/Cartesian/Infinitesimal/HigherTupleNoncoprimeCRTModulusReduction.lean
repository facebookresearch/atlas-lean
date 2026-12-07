/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
 MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleNoncoprimeCRTModulusReduction
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Two unequal reductions over a shrinking gcd

The moduli `(80,144)` reduce to `(40,24)` and the common modulus changes from `16`
to `8`. The order-three tuple `(30,90)` modulo `720` reads `(30,10)` and `(6,18)`
in the target factors, where the mixed products are `20` and `12`, respectively.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleNoncoprimeCRTModulusReductionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

local instance {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsRingHom (↾f : A ⟶ B) where
  one_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_one
  mul_hom := ConcreteCategory.ext_apply fun x ↦ f.map_mul x.1 x.2
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_zero
  add_hom := ConcreteCategory.ext_apply fun x ↦ f.map_add x.1 x.2

private abbrev T := 𝟙_ Type
private abbrev D (S : Type) [CommRing S] := higherInfinitesimalsTuple S 3 2
private abbrev A := ZMod (Nat.lcm 80 144)
private abbrev A' := ZMod (Nat.lcm 40 24)
private abbrev G := ZMod (Nat.gcd 80 144)
private abbrev G' := ZMod (Nat.gcd 40 24)

local notation "ringMap[" X "," Y "," f "]" =>
  (CommRingObjCat.Hom.mk (↾f) : CommRingObjCat.mk X ⟶ CommRingObjCat.mk Y)
local notation "tm[" X "," Y "," f "]" => map 3 2 ringMap[X,Y,f]

private abbrev sL := ZMod.castHom (Nat.gcd_dvd_left 80 144) G
private abbrev sR := ZMod.castHom (Nat.gcd_dvd_right 80 144) G
private abbrev tL := ZMod.castHom (Nat.gcd_dvd_left 40 24) G'
private abbrev tR := ZMod.castHom (Nat.gcd_dvd_right 40 24) G'
private abbrev pL := ZMod.castHom (Nat.dvd_lcm_left 80 144) (ZMod 80)
private abbrev pR := ZMod.castHom (Nat.dvd_lcm_right 80 144) (ZMod 144)
private abbrev pL' := ZMod.castHom (Nat.dvd_lcm_left 40 24) (ZMod 40)
private abbrev pR' := ZMod.castHom (Nat.dvd_lcm_right 40 24) (ZMod 24)
private abbrev rL := ZMod.castHom (by decide : 40 ∣ 80) (ZMod 40)
private abbrev rR := ZMod.castHom (by decide : 24 ∣ 144) (ZMod 24)
private abbrev rG := ZMod.castHom (by decide : Nat.gcd 40 24 ∣ Nat.gcd 80 144) G'
private abbrev rA := ZMod.castHom (by decide : Nat.lcm 40 24 ∣ Nat.lcm 80 144) A'

private abbrev sLeft := tm[ZMod 80,G,sL]
private abbrev sRight := tm[ZMod 144,G,sR]
private abbrev tLeft := tm[ZMod 40,G',tL]
private abbrev tRight := tm[ZMod 24,G',tR]
private abbrev sIso : D A ≅ pullback sLeft sRight := noncoprimeCRTHigherTupleIso 80 144 3 2
private abbrev tIso : D A' ≅ pullback tLeft tRight := noncoprimeCRTHigherTupleIso 40 24 3 2

private theorem castSquare {a b c d : ℕ} (f : ZMod a →+* ZMod b) (g : ZMod b →+* ZMod d)
    (p : ZMod a →+* ZMod c) (q : ZMod c →+* ZMod d) :
    tm[ZMod a,ZMod b,f] ≫ tm[ZMod b,ZMod d,g] =
      tm[ZMod a,ZMod c,p] ≫ tm[ZMod c,ZMod d,q] := by
  rw [← map_comp, ← map_comp]
  apply congrArg (map 3 2)
  apply CommRingObjCat.hom_ext
  exact congrArg (fun h : ZMod a →+* ZMod d ↦ (↾h : ZMod a ⟶ ZMod d))
    (RingHom.ext_zmod (g.comp f) (q.comp p))

private abbrev pullbackReduction :=
  pullback.map sLeft sRight tLeft tRight tm[ZMod 80,ZMod 40,rL] tm[ZMod 144,ZMod 24,rR]
    tm[G,G',rG] (castSquare sL rG rL tL) (castSquare sR rG rR tR)

private def values : Fin 2 → A := ![30,90]
private def coordValue (j : Fin 2) : T ⟶ A := ↾fun _ ↦ values j

private theorem words (w : Fin 4 → Fin 2) : (∏ t, coordValue (w t)) = 0 := by
  have nz : ∀ w : Fin 4 → Fin 2, (∏ t, values (w t)) = 0 := by decide
  rw [Fin.prod_univ_four]
  apply ConcreteCategory.ext_apply
  intro _
  change values (w 0) * values (w 1) * values (w 2) * values (w 3) = 0
  simpa only [Fin.prod_univ_four] using nz w

private def point : T ⟶ D A := lift A 3 2 coordValue words

private theorem point_read (j : Fin 2) : (point ≫ coord A 3 2 j) PUnit.unit = values j :=
  ConcreteCategory.congr_hom (lift_coord A 3 2 coordValue words j) PUnit.unit

private theorem read_casts {S U V : Type} [CommRing S] [CommRing U] [CommRing V]
    (x : T ⟶ D S) (f : S →+* U) (g : U →+* V) (j : Fin 2) :
    (x ≫ tm[S,U,f] ≫ tm[U,V,g] ≫ coord V 3 2 j) PUnit.unit =
      g (f ((x ≫ coord S 3 2 j) PUnit.unit)) := by
  rw [map_coord, ← Category.assoc (tm[S,U,f]), map_coord]
  rfl

private abbrev totalPath : T ⟶ pullback tLeft tRight := point ≫ tm[A,A',rA] ≫ tIso.hom
private abbrev factorPath : T ⟶ pullback tLeft tRight := point ≫ sIso.hom ≫ pullbackReduction

private def leftRead (z : T ⟶ pullback tLeft tRight) (j : Fin 2) : ZMod 40 :=
  (z ≫ pullback.fst tLeft tRight ≫ coord (ZMod 40) 3 2 j) PUnit.unit
private def rightRead (z : T ⟶ pullback tLeft tRight) (j : Fin 2) : ZMod 24 :=
  (z ≫ pullback.snd tLeft tRight ≫ coord (ZMod 24) 3 2 j) PUnit.unit

private theorem totalLeft (j : Fin 2) : leftRead totalPath j = pL' (rA (values j)) := by
  unfold leftRead totalPath
  simp only [Category.assoc]
  rw [← Category.assoc tIso.hom,
    (noncoprimeCRTHigherTupleIso_hom_fst_snd 40 24 3 2).1, read_casts, point_read]

private theorem totalRight (j : Fin 2) : rightRead totalPath j = pR' (rA (values j)) := by
  unfold rightRead totalPath
  simp only [Category.assoc]
  rw [← Category.assoc tIso.hom,
    (noncoprimeCRTHigherTupleIso_hom_fst_snd 40 24 3 2).2, read_casts, point_read]

private theorem factorLeft (j : Fin 2) : leftRead factorPath j = rL (pL (values j)) := by
  have h : pullbackReduction ≫ pullback.fst tLeft tRight =
      pullback.fst sLeft sRight ≫ tm[ZMod 80,ZMod 40,rL] := by
    unfold pullbackReduction pullback.map
    rw [pullback.lift_fst]
  unfold leftRead factorPath
  simp only [Category.assoc]
  rw [← Category.assoc pullbackReduction, h]
  simp only [Category.assoc]
  rw [← Category.assoc sIso.hom,
    (noncoprimeCRTHigherTupleIso_hom_fst_snd 80 144 3 2).1, read_casts, point_read]

private theorem factorRight (j : Fin 2) : rightRead factorPath j = rR (pR (values j)) := by
  have h : pullbackReduction ≫ pullback.snd tLeft tRight =
      pullback.snd sLeft sRight ≫ tm[ZMod 144,ZMod 24,rR] := by
    unfold pullbackReduction pullback.map
    rw [pullback.lift_snd]
  unfold rightRead factorPath
  simp only [Category.assoc]
  rw [← Category.assoc pullbackReduction, h]
  simp only [Category.assoc]
  rw [← Category.assoc sIso.hom,
    (noncoprimeCRTHigherTupleIso_hom_fst_snd 80 144 3 2).2, read_casts, point_read]

example : (leftRead totalPath 0, leftRead totalPath 1) = (30,10) ∧
    (rightRead totalPath 0, rightRead totalPath 1) = (6,18) ∧
    leftRead totalPath 0 * leftRead totalPath 1 = 20 ∧
    rightRead totalPath 0 * rightRead totalPath 1 = 12 := by
  rw [totalLeft 0, totalLeft 1, totalRight 0, totalRight 1]
  decide

example : (leftRead factorPath 0, leftRead factorPath 1) = (30,10) ∧
    (rightRead factorPath 0, rightRead factorPath 1) = (6,18) ∧
    leftRead factorPath 0 * leftRead factorPath 1 = 20 ∧
    rightRead factorPath 0 * rightRead factorPath 1 = 12 := by
  rw [factorLeft 0, factorLeft 1, factorRight 0, factorRight 1]
  decide

example : tm[A,A',rA] ≫ tIso.hom = sIso.hom ≫ pullbackReduction :=
  noncoprimeCRTHigherTupleIso_cast (by decide : 40 ∣ 80) (by decide : 24 ∣ 144) 3 2

end HigherTupleNoncoprimeCRTModulusReductionTest
