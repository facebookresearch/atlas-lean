/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteCRTModulusReduction
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Two coordinates after unequal divisor reductions

Reduce the order-three tuple `(30,60)` from moduli `(8,81,5)` to `(4,27,1)`.
The residues on both paths are `(2,0)`, `(3,6)`, and `(0,0)`, respectively.
The mixed product survives in modulus `27`, while its repeated quartic word vanishes.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleFiniteCRTModulusReductionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

local instance {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsRingHom (↾f : A ⟶ B) where
  one_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_one
  mul_hom := ConcreteCategory.ext_apply fun x ↦ f.map_mul x.1 x.2
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_zero
  add_hom := ConcreteCategory.ext_apply fun x ↦ f.map_add x.1 x.2

private def src : Fin 3 → ℕ := ![8, 81, 5]
private def dst : Fin 3 → ℕ := ![4, 27, 1]
private theorem divides : ∀ i, dst i ∣ src i := by decide
private theorem coprimeSrc : Pairwise fun i j ↦ (src i).Coprime (src j) := by
  show ∀ i j : Fin 3, i ≠ j → (src i).Coprime (src j)
  decide
private theorem coprimeDst : Pairwise fun i j ↦ (dst i).Coprime (dst j) := by
  intro i j hij
  exact Nat.Coprime.of_dvd (divides i) (divides j) (coprimeSrc hij)

private abbrev A (m : Fin 3 → ℕ) := ZMod (∏ i, m i)
private abbrev B (m : Fin 3 → ℕ) (i : Fin 3) := ZMod (m i)
private abbrev locus (R : Type) [CommRing R] := higherInfinitesimalsTuple R 3 2
private abbrev F (m : Fin 3 → ℕ) (i : Fin 3) := locus (B m i)
private abbrev Q (m : Fin 3 → ℕ) := ∏ᶜ F m
private abbrev T := 𝟙_ Type
private abbrev bigDivides : (∏ i, dst i) ∣ ∏ i, src i :=
  Finset.prod_dvd_prod_of_dvd dst src (fun i _ ↦ divides i)
private abbrev srcCRT := finiteCRTHigherTupleIso src coprimeSrc 3 2
private abbrev dstCRT := finiteCRTHigherTupleIso dst coprimeDst 3 2
local notation "tupleCast[" a "," b "," d "]" =>
  map 3 2 (CommRingObjCat.Hom.mk (↾(ZMod.castHom d (ZMod a))) :
    CommRingObjCat.mk (ZMod b) ⟶ CommRingObjCat.mk (ZMod a))

private abbrev bigCast := tupleCast[∏ i, dst i,∏ i, src i,bigDivides]
private abbrev smallCast (i : Fin 3) := tupleCast[dst i,src i,divides i]

private def values (j : Fin 2) : ℕ := ![30, 60] j
private def entry (j : Fin 2) : T ⟶ A src := ↾fun _ ↦ values j

private theorem words (w : Fin 4 → Fin 2) : (∏ j, entry (w j)) = 0 := by
  have h : ∀ w : Fin 4 → Fin 2, (∏ j, (values (w j) : A src)) = 0 := by decide
  rw [Fin.prod_univ_four]
  apply ConcreteCategory.ext_apply
  intro _
  change (values (w 0) : A src) * (values (w 1) : A src) * (values (w 2) : A src) *
    (values (w 3) : A src) = 0
  simpa only [Fin.prod_univ_four] using h w

private def point : T ⟶ locus (A src) := higherInfinitesimalsTuple.lift (A src) 3 2 entry words

private theorem pointCoord (j : Fin 2) : coord (A src) 3 2 j (point PUnit.unit) = values j :=
  ConcreteCategory.congr_hom (lift_coord (A src) 3 2 entry words j) PUnit.unit

private theorem castCoord {a b : ℕ} (d : a ∣ b) (x : locus (ZMod b)) (j : Fin 2) :
    coord (ZMod a) 3 2 j (tupleCast[a,b,d] x) =
      ZMod.castHom d (ZMod a) (coord (ZMod b) 3 2 j x) :=
  ConcreteCategory.congr_hom (map_coord 3 2
    (⟨↾(ZMod.castHom d (ZMod a))⟩ : CommRingObjCat.mk (ZMod b) ⟶
      CommRingObjCat.mk (ZMod a)) j) x

private abbrev productPath : locus (A src) ⟶ Q dst := bigCast ≫ dstCRT.hom
private abbrev factorMap := Limits.Pi.map (f := F src) (g := F dst) smallCast
private abbrev factorPath : locus (A src) ⟶ Q dst := srcCRT.hom ≫ factorMap

private def read (f : locus (A src) ⟶ Q dst) (i : Fin 3) (j : Fin 2) : B dst i :=
  coord (B dst i) 3 2 j (Pi.π (F dst) i (f (point PUnit.unit)))

private theorem readProduct (i : Fin 3) (j : Fin 2) : read productPath i j = values j := by
  change coord (B dst i) 3 2 j (Pi.π (F dst) i (dstCRT.hom (bigCast (point PUnit.unit)))) = _
  rw [finiteCRTHigherTupleIso_hom_coord, castCoord, pointCoord]
  exact (congrArg (ZMod.castHom (Finset.dvd_prod_of_mem dst (Finset.mem_univ i)) (B dst i))
    (map_natCast (ZMod.castHom bigDivides (A dst)) (values j))).trans (map_natCast _ _)

private theorem readFactors (i : Fin 3) (j : Fin 2) : read factorPath i j = values j := by
  have h := ConcreteCategory.congr_hom (Pi.map_π (f := F src) (g := F dst) smallCast i)
    (srcCRT.hom (point PUnit.unit))
  change Pi.π (F dst) i (factorMap (srcCRT.hom (point PUnit.unit))) =
    smallCast i (Pi.π (F src) i (srcCRT.hom (point PUnit.unit))) at h
  unfold read
  change coord (B dst i) 3 2 j
    (Pi.π (F dst) i (factorMap (srcCRT.hom (point PUnit.unit)))) = _
  rw [h, castCoord, finiteCRTHigherTupleIso_hom_coord, pointCoord]
  exact (congrArg (ZMod.castHom (divides i) (B dst i))
    (map_natCast (ZMod.castHom (Finset.dvd_prod_of_mem src (Finset.mem_univ i)) (B src i))
      (values j))).trans (map_natCast _ _)

private def expected (i : Fin 3) (j : Fin 2) : B dst i :=
  if j = 0 then (![2, 3, 0] : Fin 3 → ℕ) i else (![0, 6, 0] : Fin 3 → ℕ) i

example (i : Fin 3) (j : Fin 2) :
    read productPath i j = expected i j ∧ read factorPath i j = expected i j := by
  have h : ∀ i j, (values j : B dst i) = expected i j := by decide
  exact ⟨(readProduct i j).trans (h i j), (readFactors i j).trans (h i j)⟩

example : read productPath 1 0 * read productPath 1 1 = 18 ∧
    read factorPath 1 0 * read factorPath 1 1 = 18 := by
  simp only [readProduct, readFactors]
  decide

private theorem repeatedWord (f : locus (A src) ⟶ Q dst) :
    read f 1 0 * read f 1 1 * read f 1 0 * read f 1 1 = 0 := by
  have h := prod_coord (B dst 1) 3 2 (point ≫ f ≫ Pi.π (F dst) 1)
    (![0, 1, 0, 1] : Fin 4 → Fin 2)
  rw [Fin.prod_univ_four] at h
  exact ConcreteCategory.congr_hom h PUnit.unit

example : read productPath 1 0 * read productPath 1 1 * read productPath 1 0 *
    read productPath 1 1 = 0 := repeatedWord productPath
example : read factorPath 1 0 * read factorPath 1 1 * read factorPath 1 0 *
    read factorPath 1 1 = 0 := repeatedWord factorPath

example : productPath = factorPath := finiteCRTHigherTupleIso_cast dst src divides coprimeSrc 3 2

end HigherTupleFiniteCRTModulusReductionTest
