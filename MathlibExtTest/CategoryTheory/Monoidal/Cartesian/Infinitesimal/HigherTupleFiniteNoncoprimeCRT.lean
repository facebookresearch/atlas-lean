/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteNoncoprimeCRT
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Algebra.BigOperators.Fin

/-!
Modulo 8, 12 and 27 the pairwise gcds are 4, 1 and 3, although the common gcd is
1. Compatible order-two tuples recombine modulo 216, and agreement modulo the
common gcd does not suffice.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleFiniteNoncoprimeCRTTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

local instance {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsRingHom (↾f : A ⟶ B) where
  one_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_one
  mul_hom := ConcreteCategory.ext_apply fun x ↦ f.map_mul x.1 x.2
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_zero
  add_hom := ConcreteCategory.ext_apply fun x ↦ f.map_add x.1 x.2

private abbrev T := 𝟙_ Type
private abbrev D (S : Type) [CommRing S] := higherInfinitesimalsTuple S 2 2
private abbrev J := Fin 3
private def moduli : J → ℕ := ![8, 12, 27]
private abbrev L := ZMod (Finset.univ.lcm moduli)
private theorem nonzero : ∀ i, moduli i ≠ 0 := by decide
private abbrev e := finiteNoncoprimeCRTTupleEquiv (T := T) moduli 2 2 nonzero
private abbrev residue (i : J) : L →+* ZMod (moduli i) :=
  ZMod.castHom (Finset.dvd_lcm (Finset.mem_univ i)) _
private abbrev gcdLeft (i j : J) :=
  ZMod.castHom (Nat.gcd_dvd_left (moduli i) (moduli j)) (ZMod (Nat.gcd (moduli i) (moduli j)))
private abbrev gcdRight (i j : J) :=
  ZMod.castHom (Nat.gcd_dvd_right (moduli i) (moduli j)) (ZMod (Nat.gcd (moduli i) (moduli j)))

private def point {S : Type} [CommRing S] (a : Fin 2 → S) (h : ∀ i j l, a i * a j * a l = 0) :
    T ⟶ D S := lift S 2 2 (fun i ↦ ↾fun _ ↦ a i) (fun w ↦ by
  rw [Fin.prod_univ_three]
  exact ConcreteCategory.ext_apply fun _ ↦ h (w 0) (w 1) (w 2))

private theorem point_read {S : Type} [CommRing S] (a : Fin 2 → S)
    (h : ∀ i j l, a i * a j * a l = 0) (c : Fin 2) :
    (point a h ≫ coord S 2 2 c) PUnit.unit = a c :=
  ConcreteCategory.congr_hom (lift_coord S 2 2 _ _ c) PUnit.unit

private def src : Fin 2 → L := ![6, 30]
private theorem srcWords : ∀ i j l, src i * src j * src l = 0 := by decide
private abbrev source := point src srcWords

private theorem forward_read (i : J) (c : Fin 2) :
    ((e source).val i ≫ coord (ZMod (moduli i)) 2 2 c) PUnit.unit = residue i (src c) := by
  let f : CommRingObjCat.mk L ⟶ CommRingObjCat.mk (ZMod (moduli i)) :=
    CommRingObjCat.Hom.mk (↾(residue i))
  change ((source ≫ map 2 2 f) ≫ coord (ZMod (moduli i)) 2 2 c) PUnit.unit = _
  rw [Category.assoc, map_coord, ← Category.assoc]
  change residue i ((source ≫ coord L 2 2 c) PUnit.unit) = _
  rw [point_read]

/-- The forward map reads distinct nonzero mixed products modulo 8 and 27. -/
example :
    ((e source).val 0 ≫ coord (ZMod (moduli 0)) 2 2 0) PUnit.unit *
      ((e source).val 0 ≫ coord (ZMod (moduli 0)) 2 2 1) PUnit.unit = 4 ∧
    ((e source).val 2 ≫ coord (ZMod (moduli 2)) 2 2 0) PUnit.unit *
      ((e source).val 2 ≫ coord (ZMod (moduli 2)) 2 2 1) PUnit.unit = 18 := by
  rw [forward_read 0 0, forward_read 0 1, forward_read 2 0, forward_read 2 1]
  decide

private def inputs : ∀ i : J, Fin 2 → ZMod (moduli i) :=
  Fin.cases ![2, 6] (Fin.cases ![6, 6] (fun _ ↦ ![15, 6]))
private theorem inputWords (i : J) : ∀ a b c, inputs i a * inputs i b * inputs i c = 0 := by
  have h : ∀ i a b c, inputs i a * inputs i b * inputs i c = 0 := by decide
  exact h i
private theorem castsAgree : ∀ i j c, gcdLeft i j (inputs i c) = gcdRight i j (inputs j c) := by
  decide

private def supplied : FiniteCRTTupleFamily moduli 2 2 T := by
  refine ⟨fun i ↦ point (inputs i) (inputWords i), ?_⟩
  intro i j
  apply hom_ext (ZMod (Nat.gcd (moduli i) (moduli j))) 2 2
  intro c
  apply ConcreteCategory.ext_apply
  intro t
  cases t
  rw [Category.assoc, Category.assoc, map_coord, map_coord, ← Category.assoc, ← Category.assoc]
  change gcdLeft i j ((point (inputs i) (inputWords i) ≫ coord (ZMod (moduli i)) 2 2 c)
    PUnit.unit) = gcdRight i j ((point (inputs j) (inputWords j) ≫ coord (ZMod (moduli j)) 2 2 c)
      PUnit.unit)
  rw [point_read, point_read]
  exact castsAgree i j c

private def answer : Fin 2 → L := ![42, 6]
private theorem answerReads : ∀ i c, residue i (answer c) = inputs i c := by decide

private theorem candidate (c : Fin 2) (z : L) (h : ∀ i, residue i z = inputs i c) :
    z = answer c := by
  obtain ⟨u, hu⟩ := ZMod.intCast_surjective z
  obtain ⟨v, hv⟩ := ZMod.intCast_surjective (answer c)
  have e (i : J) : (u : ZMod (moduli i)) = (v : ZMod (moduli i)) := by
    have h' := (h i).trans (answerReads i c).symm
    rw [← hu, ← hv, map_intCast, map_intCast] at h'
    exact h'
  have h₀ : (8 : ℤ) ∣ v - u := (ZMod.intCast_eq_intCast_iff_dvd_sub u v 8).mp (e 0)
  have h₁ : (12 : ℤ) ∣ v - u := (ZMod.intCast_eq_intCast_iff_dvd_sub u v 12).mp (e 1)
  have h₂ : (27 : ℤ) ∣ v - u := (ZMod.intCast_eq_intCast_iff_dvd_sub u v 27).mp (e 2)
  rw [← hu, ← hv]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub u v _).mpr
    (Int.coe_lcm_dvd (Int.coe_lcm_dvd h₀ h₁) h₂)

private theorem inverse_read (c : Fin 2) :
    (e.symm supplied ≫ coord L 2 2 c) PUnit.unit = answer c := by
  unfold e finiteNoncoprimeCRTTupleEquiv
  simp only [Equiv.coe_fn_symm_mk, lift_coord]
  apply candidate
  intro i
  let x (j : J) : ZMod (moduli j) := (supplied.val j ≫ coord (ZMod (moduli j)) 2 2 c) PUnit.unit
  have compatible (j l : J) : gcdLeft j l (x j) = gcdRight j l (x l) := by
    change gcdLeft j l ((point (inputs j) (inputWords j) ≫ coord (ZMod (moduli j)) 2 2 c)
        PUnit.unit) =
      gcdRight j l ((point (inputs l) (inputWords l) ≫ coord (ZMod (moduli l)) 2 2 c) PUnit.unit)
    rw [point_read, point_read]
    exact castsAgree j l c
  have h : ∃ z : L, ∀ j, residue j z = x j := exists_residue moduli nonzero x compatible
  change residue i h.choose = inputs i c
  exact (h.choose_spec i).trans (point_read (inputs i) (inputWords i) c)

/-- Independent compatible inputs yield `(42,6)`, whose mixed product is 36 modulo 216. -/
example : (e.symm supplied ≫ coord L 2 2 0) PUnit.unit = 42 ∧
    (e.symm supplied ≫ coord L 2 2 1) PUnit.unit = 6 ∧
    (e.symm supplied ≫ coord L 2 2 0) PUnit.unit *
      (e.symm supplied ≫ coord L 2 2 1) PUnit.unit = 36 := by
  rw [inverse_read 0, inverse_read 1]
  decide

private def bad : Fin 2 → ZMod (moduli 0) := ![0, 6]
private theorem badWords : ∀ i j l, bad i * bad j * bad l = 0 := by decide

/-- This pair of native tuples cannot belong to a compatible family: the first
coordinates disagree modulo 4, even though the gcd of all three moduli is 1. -/
example : ¬ ∃ x : FiniteCRTTupleFamily moduli 2 2 T,
    x.val 0 = point bad badWords ∧ x.val 1 = point (inputs 1) (inputWords 1) := by
  rintro ⟨x, h₀, h₁⟩
  have h := x.property 0 1
  rw [h₀, h₁] at h
  let l : CommRingObjCat.mk (ZMod (moduli 0)) ⟶
      CommRingObjCat.mk (ZMod (Nat.gcd (moduli 0) (moduli 1))) :=
    CommRingObjCat.Hom.mk (↾(gcdLeft 0 1))
  let r : CommRingObjCat.mk (ZMod (moduli 1)) ⟶
      CommRingObjCat.mk (ZMod (Nat.gcd (moduli 0) (moduli 1))) :=
    CommRingObjCat.Hom.mk (↾(gcdRight 0 1))
  change point bad badWords ≫ map 2 2 l = point (inputs 1) (inputWords 1) ≫ map 2 2 r at h
  let p₀ := coord (ZMod (Nat.gcd (moduli 0) (moduli 1))) 2 2 0
  have h' : (point bad badWords ≫ map 2 2 l) ≫ p₀ =
      (point (inputs 1) (inputWords 1) ≫ map 2 2 r) ≫ p₀ := congrArg (· ≫ p₀) h
  have hl : map 2 2 l ≫ p₀ = coord (ZMod (moduli 0)) 2 2 0 ≫ l.hom := map_coord 2 2 l 0
  have hr : map 2 2 r ≫ p₀ = coord (ZMod (moduli 1)) 2 2 0 ≫ r.hom := map_coord 2 2 r 0
  rw [Category.assoc, Category.assoc, hl, hr, ← Category.assoc, ← Category.assoc] at h'
  have h'' := ConcreteCategory.congr_hom h' PUnit.unit
  change gcdLeft 0 1 ((point bad badWords ≫ coord (ZMod (moduli 0)) 2 2 0) PUnit.unit) =
    gcdRight 0 1 ((point (inputs 1) (inputWords 1) ≫ coord (ZMod (moduli 1)) 2 2 0)
      PUnit.unit) at h''
  rw [point_read, point_read] at h''
  exact (by decide : gcdLeft 0 1 (bad 0) ≠ gcdRight 0 1 (inputs 1 0)) h''

private abbrev emptyModuli (_ : Fin 0) : ℕ := 1
private abbrev emptyEquiv :=
  finiteNoncoprimeCRTTupleEquiv (T := T) emptyModuli 2 2 (fun i ↦ i.elim0)
private abbrev emptyFamily : FiniteCRTTupleFamily emptyModuli 2 2 T :=
  ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- The actual inverse for the empty family is a tuple over `ZMod 1`. -/
example (j : Fin 2) : (emptyEquiv.symm emptyFamily ≫ coord (ZMod 1) 2 2 j) PUnit.unit = 0 :=
  Subsingleton.elim _ _

end HigherTupleFiniteNoncoprimeCRTTests
