/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualUnitCountIdeal
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
In characteristic five, the three counts in cubic words are units. The reduced
field reflects the words, but the cubic truncation of the polynomial ring does
not: the word `001` at `((x,1),(2x,0))` has coefficient `4x²`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleDualUnitCountIdealTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev P := 𝟙_ Type
private abbrev F := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev locus (R : Type) [CommRingObj R] := higherInfinitesimalsTuple R 2 2
private abbrev aug (S : Type) [CommRing S] :
    CommRingObjCat.mk (dualNumberObj S) ⟶ CommRingObjCat.mk S := ⟨dualNumberObj.fstHom S⟩

local notation "inc[" R "]" =>
  (polynomialLocus.ι R (Int.castRingHom (P ⟶ R)) (higherInfinitesimalEquations 2 2) :
    locus R ⟶ ∏ᶜ fun _ : Fin 2 ↦ R)

private abbrev square (S : Type) [CommRing S] :=
  IsPullback (map 2 2 (aug S)) (inc[dualNumberObj S]) (inc[S])
    (Limits.Pi.map fun _ : Fin 2 ↦ dualNumberObj.fstHom S)

private def constant (S : Type) [CommRing S] : S →+* (P ⟶ S) where
  toFun a := ↾fun _ ↦ a
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem fieldUnits (j : ℕ) (hj : 0 < j) (hle : j ≤ 3) : IsUnit (j : F) := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff j 5).mp hz
  have := Nat.le_of_dvd hj hd
  omega

private theorem globalUnits {S : Type} [CommRing S] (f : F →+* S)
    (j : ℕ) (hj : 0 < j) (hle : j ≤ 3) : IsUnit (j : P ⟶ S) := by
  let r := (constant S).comp f
  simpa only [map_natCast r] using (fieldUnits j hj hle).map r

private theorem positive : square F := by
  apply (isPullback_map_iff_reflects_words 2 2 (aug F)).2
  intro T a ha w
  have vanishes (i : Fin 2) : a i ≫ dualNumberObj.fstHom F = 0 := by
    apply ConcreteCategory.hom_ext
    intro t
    have h := ConcreteCategory.congr_hom (ha (fun _ ↦ i)) t
    rw [Fin.prod_univ_three] at h
    change (a i t).1 * (a i t).1 * (a i t).1 = 0 at h
    exact (mul_eq_zero.mp h).elim (fun h' ↦ (mul_eq_zero.mp h').elim id id) id
  let e (i : Fin 2) := a i ≫ dualNumberObj.sndHom F
  have hpair (i : Fin 2) : a i = dualNumberObj.mk 0 (e i) := by
    apply dualNumberObj.hom_ext
    · rw [dualNumberObj.mk_fstHom, vanishes]
    · exact (dualNumberObj.mk_sndHom 0 (e i)).symm
  rw [Fin.prod_univ_three]
  simp only [hpair, dualNumberObj.mk_mul_mk, zero_mul, mul_zero, add_zero,
    ← dualNumberObj.zero_eq_mk]

private def posEntries (i : Fin 2) : P ⟶ dualNumberObj F :=
  dualNumberObj.mk 0 (constant F (![2, 3] i))
private theorem posWords (w : Fin 3 → Fin 2) : (∏ j, posEntries (w j)) = 0 := by
  rw [Fin.prod_univ_three]
  simp only [posEntries, dualNumberObj.mk_mul_mk, zero_mul, mul_zero, add_zero,
    ← dualNumberObj.zero_eq_mk]
private abbrev posTuple := lift (dualNumberObj F) 2 2 posEntries posWords

example : (posTuple ≫ coord (dualNumberObj F) 2 2 0) PUnit.unit = (0, 2) ∧
    (posTuple ≫ map 2 2 (aug F) ≫ coord F 2 2 1) PUnit.unit = 0 := by
  constructor
  · rw [lift_coord]
    rfl
  · rw [map_coord, ← Category.assoc, lift_coord]
    change (posEntries 1 ≫ dualNumberObj.fstHom F) PUnit.unit = 0
    rw [posEntries, dualNumberObj.mk_fstHom]
    rfl

private abbrev truncate : Ideal (Polynomial F) := Ideal.span {Polynomial.X ^ 3}
private abbrev A := Polynomial F ⧸ truncate
private abbrev q := Ideal.Quotient.mk truncate
private abbrev x : A := q Polynomial.X

private theorem cube_x : x ^ 3 = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem obstruction : (4 : A) * x ^ 2 ≠ 0 := by
  intro h
  have hz : q ((4 : Polynomial F) * Polynomial.X ^ 2) = 0 := by
    simpa only [map_mul, map_pow, map_ofNat] using h
  have dv : (Polynomial.X : Polynomial F) ^ 3 ∣ (4 : Polynomial F) * Polynomial.X ^ 2 :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hc := Polynomial.X_pow_dvd_iff.mp dv 2 (by decide)
  have hc' : (4 : F) = 0 := by
    simpa [Polynomial.coeff_mul_X_pow'] using hc
  exact (by decide : (4 : F) ≠ 0) hc'

private def a (i : Fin 2) : A := ![1, 2] i * x
private def eps (i : Fin 2) : A := ![1, 0] i
private def b (i : Fin 2) : P ⟶ dualNumberObj A :=
  dualNumberObj.mk (constant A (a i)) (constant A (eps i))

private theorem augmented_words (w : Fin 3 → Fin 2) :
    (∏ j, b (w j) ≫ (aug A).hom) = 0 := by
  rw [Fin.prod_univ_three]
  simp only [b, dualNumberObj.mk_fstHom]
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  change a (w 0) * a (w 1) * a (w 2) = 0
  unfold a
  calc
    _ = (![1, 2] (w 0) * ![1, 2] (w 1) * ![1, 2] (w 2) : A) * x ^ 3 := by ring
    _ = 0 := by rw [cube_x, mul_zero]

private abbrev word : Fin 3 → Fin 2 := ![0, 0, 1]
private theorem bad_read :
    (((∏ j, b (word j)) ≫ dualNumberObj.sndHom A) PUnit.unit) = 4 * x ^ 2 := by
  simp only [Fin.prod_univ_three, b, dualNumberObj.mk_mul_mk, dualNumberObj.mk_sndHom]
  change (1 * x) * (1 * x) * 0 + ((1 * x) * 1 + 1 * (1 * x)) * (2 * x) = _
  ring

example : ¬ square A := by
  intro h
  have hw := (isPullback_map_iff_reflects_words 2 2 (aug A)).1 h P b augmented_words word
  have hread := ConcreteCategory.congr_hom
    (congrArg (fun f : P ⟶ dualNumberObj A ↦ f ≫ dualNumberObj.sndHom A) hw) PUnit.unit
  exact obstruction (bad_read.symm.trans hread)

example : ∀ j : ℕ, 0 < j → j ≤ 3 → IsUnit (j : P ⟶ A) :=
  globalUnits (q.comp Polynomial.C)

example (I : Ideal (P ⟶ F)) (hI : ∃ a : Fin 2 → (P ⟶ F), Ideal.span (Set.range a) = I)
    (hn : I ^ 3 = ⊥) : I ^ 2 = ⊥ :=
  (isPullback_dualAugmentation_iff_ideal_powers_of_unit_counts (CommRingObjCat.mk F)
    2 2 (by decide) (by decide) (globalUnits (RingHom.id F))).1 positive I hI hn

end HigherTupleDualUnitCountIdealTests
