/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# Primitive 3-adic counts and the least point degree on the Cassels–Guy cubic
-/

namespace CubicSurface
open Polynomial Module
private abbrev R (j : ℕ) :=
  ZMod (3 ^ (j + 3))

private abbrev F {K : Type*} [CommRing K] (x y z w : K) :=
  5 * x ^ 3 + 9 * y ^ 3 + 10 * z ^ 3 + 12 * w ^ 3

private abbrev red (j : ℕ) (i : ℕ) (h : i ≤ j + 3) : R j →+* ZMod (3 ^ i) :=
  ZMod.castHom (pow_dvd_pow 3 h) _

private abbrev r3 (j : ℕ) : R j →+* ZMod 3 :=
  red j 1 (by omega)

private abbrev r9 (j : ℕ) : R j →+* ZMod 9 :=
  red j 2 (by omega)

private abbrev r27 (j : ℕ) : R j →+* ZMod 27 :=
  red j 3 (by omega)

private lemma unitTest (j : ℕ) (a : R j) : IsUnit a ↔ r3 j a ≠ 0 := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
  rw [map_natCast, ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_three (by omega), ne_eq,
    ZMod.natCast_eq_zero_iff]

private lemma fiberCard {m n : ℕ} (mn : m ∣ n) (m0 : 0 < m) (_n0 : 0 < n) (a : ZMod m) :
    Nat.card { x : ZMod n // ZMod.castHom mn (ZMod m) x = a } = n / m := by
  let f : ZMod n →+ ZMod m := (ZMod.castHom mn (ZMod m)).toAddMonoidHom
  have onto : Function.Surjective f := ZMod.castHom_surjective mn
  have h := AddSubgroup.card_ker_mul_card_of_surjective onto
  rw [Nat.card_zmod, Nat.card_zmod] at h
  exact
    (Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective onto a)).trans
      ((Nat.mul_div_cancel (Nat.card f.ker) m0).symm.trans
        (congrArg (fun z : ℕ => z / m) h))

private lemma fibers {X Y : Type*} [Finite Y] [Finite X] (f : X → Y) (p : Y → Prop)
    (n : ℕ) (size : ∀ y, p y → Nat.card { x : X // f x = y } = n) :
    Nat.card { x : X // p (f x) } = Nat.card { y : Y // p y } * n := by
  classical
  let e : { x : X // p (f x) } ≃ Σ y : { y : Y // p y }, { x : X // f x = y.val } :=
    { toFun := fun x => ⟨⟨f x.val, x.prop⟩, ⟨x.val, rfl⟩⟩,
      invFun := fun ⟨y, x⟩ => ⟨x.val, (congrArg p x.prop).mpr y.prop⟩,
      left_inv := fun _ => rfl,
      right_inv := by rintro ⟨⟨y, py⟩, ⟨x, h⟩⟩; change f x = y at h; subst y; rfl }
  let _casselsFiniteTargets := Fintype.ofFinite Y; rw [Nat.card_congr e, Nat.card_sigma]
  simp only [fun y : { y : Y // p y } => size y.val y.prop, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  rfl

private lemma cubeCount (j : ℕ) (b : R j) (good : r9 j b = 1 ∨ r9 j b = -1) :
    Nat.card { x : R j // x ^ 3 = b } = 3 := by
  classical
  let _casselsUnitsCyclic : IsCyclic (R j)ˣ :=
    ZMod.isCyclic_units_of_prime_pow 3 Nat.prime_three (by decide) _
  let f : (R j)ˣ →* (R j)ˣ := powMonoidHom 3
  have cardU : Nat.card (R j)ˣ = 2 * 3 ^ (j + 2) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ Nat.prime_three]
    ring
  have gcd : Nat.gcd (Nat.card (R j)ˣ) 3 = 3 := by
    rw [cardU, Nat.gcd_eq_right]
    exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have ker : Nat.card f.ker = 3 := (IsCyclic.card_powMonoidHom_ker (R j)ˣ 3).trans gcd
  have image : Nat.card f.range = 2 * 3 ^ (j + 1) := by
    change Nat.card (powMonoidHom 3 : (R j)ˣ →* (R j)ˣ).range = _
    rw [IsCyclic.card_powMonoidHom_range, gcd, cardU, pow_succ 3 (j + 1), ← mul_assoc,
      Nat.mul_div_cancel _ (by decide)]
  let S := { x : R j // r9 j x = 1 ∨ r9 j x = -1 }
  have nine : 9 ∣ 3 ^ (j + 3) := pow_dvd_pow 3 (show 2 ≤ j + 3 by omega)
  have sz : Nat.card S = 2 * 3 ^ (j + 1) := by
    change Nat.card { x : R j // (fun y : ZMod 9 => y = 1 ∨ y = -1) (r9 j x) } = _
    rw [fibers (r9 j) (fun y : ZMod 9 => y = 1 ∨ y = -1) (3 ^ (j + 3) / 9)
        (fun y _ => fiberCard nine (by decide) (by positivity) y),
      show Nat.card { y : ZMod 9 // y = 1 ∨ y = -1 } = 2 by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide,
      show 3 ^ (j + 3) / 9 = 3 ^ (j + 1) from by
        rw [show j + 3 = (j + 1) + 2 by omega, pow_add, show (3 : ℕ) ^ 2 = 9 by decide,
          Nat.mul_div_cancel _ (by decide)]]
  let inc (x : f.range) : S :=
    ⟨x.val.val, by
      obtain ⟨t, eq⟩ := x.prop; change (t ^ 3 : (R j)ˣ) = x.val at eq
      rw [← eq, Units.val_pow_eq_pow_val, map_pow]; have u := IsUnit.map (r9 j) t.isUnit
      have test : ∀ v : (ZMod 9)ˣ, (v.val) ^ 3 = 1 ∨ v.val ^ 3 = -1 := by decide +kernel
      simpa only [u.unit_spec] using test u.unit⟩
  have inj : Function.Injective inc := by
    intro a b e
    exact Subtype.ext (Units.ext (congrArg Subtype.val e))
  have onto := inj.bijective_of_nat_card_le (sz.trans image.symm).le
  obtain ⟨v, eq⟩ := onto.2 ⟨b, good⟩; have val : v.val.val = b := congrArg Subtype.val eq
  have ux (x : R j) (hx : x ^ 3 = b) : IsUnit x := by
    have u : IsUnit b := val ▸ v.val.isUnit
    rw [← hx, isUnit_pow_iff (by decide : 3 ≠ 0)] at u; exact u
  let e : { x : R j // x ^ 3 = b } ≃ { u : (R j)ˣ // f u = v.val } :=
    {
      toFun := fun x =>
        ⟨(ux x.val x.prop).unit,
          Units.ext
            (by
              change ((ux x.val x.prop).unit.val) ^ 3 = v.val.val
              rw [IsUnit.unit_spec, x.prop, val])⟩,
      invFun := fun u => ⟨u.val.val, (congrArg Units.val u.prop).trans val⟩,
      left_inv := fun x => Subtype.ext (ux x.val x.prop).unit_spec,
      right_inv := fun u =>
        Subtype.ext
          (Units.ext (ux u.val.val ((congrArg Units.val u.prop).trans val)).unit_spec) }
  obtain ⟨t, et⟩ := v.prop; apply (Nat.card_congr e).trans; rw [← et]
  exact (Nat.card_congr (f.fiberEquivKer t)).trans ker

private abbrev prim {n : ℕ} (x y z w : ZMod n) :=
  IsUnit x ∨ IsUnit y ∨ IsUnit z ∨ IsUnit w

private abbrev Quad (A : Type) :=
  A × A × A × A

private abbrev solution (n : ℕ) (v : Quad (ZMod n)) :=
  prim v.1 v.2.1 v.2.2.1 v.2.2.2 ∧ F v.1 v.2.1 v.2.2.1 v.2.2.2 = 0

private abbrev d3 : ZMod 9 →+* ZMod 3 :=
  ZMod.castHom (by decide : 3 ∣ 9) _

private abbrev e3 : ZMod 27 →+* ZMod 3 :=
  ZMod.castHom (by decide : 3 ∣ 27) _

private lemma downNine (j : ℕ) (x : R j) : d3 (r9 j x) = r3 j x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, map_natCast, map_natCast]

private lemma downHigh (j : ℕ) (x : R j) : e3 (r27 j x) = r3 j x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, map_natCast, map_natCast]

private lemma finite9 :
    ∀ x z w : ZMod 9,
      5 * x ^ 3 + 10 * z ^ 3 + 12 * w ^ 3 = 0 →
        (d3 x = 0 ∧ d3 z = 0 ∧ d3 w = 0) ∨ (d3 z ≠ 0 ∧ d3 w = d3 z) :=
  by decide +kernel

private lemma primitiveHigh {j : ℕ} {x y z w : R j} (pr : prim x y z w)
    (eq : F x y z w = 0) : r3 j z ≠ 0 ∧ r3 j w = r3 j z := by
  have low := congrArg (r9 j) eq
  simp only [F, map_add, map_mul, map_pow, map_ofNat, map_zero,
    show (9 : ZMod 9) = 0 by
  decide, zero_mul, add_zero] at low
  have e := finite9 _ _ _ low; simp only [downNine] at e; apply e.resolve_left
  rintro ⟨hx, hz, hw⟩
  have kill (s : R j) (h : r3 j s = 0) : (r27 j s) ^ 3 = 0 :=
    (by decide +kernel : ∀ t : ZMod 27, e3 t = 0 → t ^ 3 = 0) _ ((downHigh _ _).trans h)
  have H := congrArg (r27 j) eq
  simp only [F, map_add, map_mul, map_pow, map_ofNat, map_zero, kill x hx, kill z hz,
    kill w hw, mul_zero, add_zero, zero_add] at H
  have hy := (by decide +kernel : ∀ t : ZMod 27, 9 * t ^ 3 = 0 → e3 t = 0) _ H
  rw [downHigh] at hy; simp only [prim, unitTest, hx, hy, hz, hw, or_self] at pr
  exact pr rfl

private lemma targetCube {j : ℕ} (y z w : R j) (hz : r3 j z ≠ 0) (hw : r3 j w = r3 j z) :
    Nat.card { x : R j // F x y z w = 0 } = 3 := by
  have u : IsUnit (5 : R j) := (unitTest ..).mpr (by rw [map_ofNat]; decide)
  let a := u.unit; let t : R j := a⁻¹.val * (-(9 * y ^ 3 + 10 * z ^ 3 + 12 * w ^ 3))
  have ht : 5 * t = -(9 * y ^ 3 + 10 * z ^ 3 + 12 * w ^ 3) := by
    change 5 * ((a⁻¹).val * _) = _; rw [← mul_assoc, ← u.unit_spec, a.mul_inv, one_mul]
  have eq (x : R j) : F x y z w = 0 ↔ x ^ 3 = t := by
    constructor
    · intro h; apply u.mul_left_cancel; dsimp [F] at h; linear_combination h - ht
    · rintro e; dsimp [F]; rw [e]; linear_combination ht
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq)]; apply cubeCount
  have e := congrArg (r9 j) ht
  simp only [map_mul, map_add, map_neg, map_pow, map_ofNat,
    show (9 : ZMod 9) = 0 by decide, zero_mul, zero_add] at e
  exact
    (by decide +kernel :
        ∀ z w t : ZMod 9,
          d3 z ≠ 0 → d3 w = d3 z → 5 * t = -(10 * z ^ 3 + 12 * w ^ 3) → t = 1 ∨ t = -1)
      _ _ _ (by rwa [downNine]) (by rwa [downNine, downNine]) e

private lemma count3 {A B : Type*} [Finite A] (p : A → Prop) (q : A → B → Prop) [Finite B]
    (n : ℕ) (hn : ∀ a, p a → Nat.card { b : B // q a b } = n) :
    Nat.card { ab : A × B // p ab.1 ∧ q ab.1 ab.2 } = Nat.card { a : A // p a } * n := by
  classical
  let e :
    { ab : A × B // p ab.1 ∧ q ab.1 ab.2 } ≃
      Σ a : { a : A // p a }, { b : B // q a.val b } :=
    { toFun := fun t => ⟨⟨t.val.1, t.prop.1⟩, ⟨t.val.2, t.prop.2⟩⟩,
      invFun := fun ⟨a, b⟩ => ⟨(a.val, b.val), a.prop, b.prop⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  let _casselsFiniteBase := Fintype.ofFinite A; rw [Nat.card_congr e, Nat.card_sigma]
  simp only [fun a : { a : A // p a } => hn a.val a.prop, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  rfl

private lemma chartCount (j : ℕ) :
    Nat.card { t : R j × R j × R j // F t.1 t.2.1 1 t.2.2 = 0 } = 3 ^ (2 * (j + 3)) := by
  let qd := 3 ^ (j + 3); let p (w : R j) := r3 j w = 1
  have size (w : R j) (h : p w) :
    Nat.card { t : R j × R j // F t.1 t.2 1 w = 0 } = qd * 3 := by
    let A := { t : R j × R j // F t.1 t.2 1 w = 0 }
    let B := { t : R j × R j // True ∧ F t.2 t.1 1 w = 0 }
    let e : A ≃ B :=
      { toFun := fun a => ⟨(a.val.2, a.val.1), trivial, a.prop⟩,
        invFun := fun a => ⟨(a.val.2, a.val.1), a.prop.2⟩, left_inv := fun _ => rfl,
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e,
      count3 (fun _ : R j => True) (fun y x => F x y 1 w = 0) 3
        (fun y _ => targetCube y 1 w (by rw [map_one]; decide) (by rwa [map_one])),
      Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)), Nat.card_zmod]
  have eqv :
    { t : R j × R j × R j // F t.1 t.2.1 1 t.2.2 = 0 } ≃
      { t : R j × (R j × R j) // p t.1 ∧ F t.2.1 t.2.2 1 t.1 = 0 } :=
    {
      toFun := fun ⟨⟨x, y, w⟩, h⟩ =>
        ⟨(w, x, y), by
          have e :=
            primitiveHigh (x := x) (y := y) (z := 1) (w := w)
              (Or.inr (Or.inr (Or.inl isUnit_one))) h
          simpa [p] using e.2, h⟩,
      invFun := fun ⟨⟨w, x, y⟩, h⟩ => ⟨(x, y, w), h.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  rw [Nat.card_congr eqv, count3 p _ _ size]
  have cnt : Nat.card { w : R j // p w } = 3 ^ (j + 2) := by
    exact
      (fiberCard (dvd_pow_self 3 (by omega : j + 3 ≠ 0)) (by decide) (by positivity)
            1).trans
        (by rw [pow_succ 3 (j + 2), Nat.mul_div_cancel _ (by decide)])
  rw [cnt]; dsimp [qd]
  rw [show 2 * (j + 3) = (j + 2) + (j + 3) + 1 by omega, pow_succ 3 ((j + 2) + (j + 3)),
    pow_add 3 (j + 2) (j + 3), mul_assoc]

private lemma primitiveCount (j : ℕ) :
    Nat.card { v : Quad (R j) // solution _ v } = 2 * 3 ^ (3 * (j + 3) - 1) := by
  let S := { v : Quad (R j) // solution _ v }
  let C := { t : R j × R j × R j // F t.1 t.2.1 1 t.2.2 = 0 }
  have scale (b x y z w : R j) : F (b * x) (b * y) (b * z) (b * w) = b ^ 3 * F x y z w :=
    by dsimp [F]; ring
  let norm (t : S) : (R j)ˣ :=
    ((unitTest j t.val.2.2.1).mpr (primitiveHigh t.prop.1 t.prop.2).1).unit
  let e : S ≃ (R j)ˣ × C :=
    {
      toFun := fun t =>
        let u := norm t
        (u,
          ⟨((u⁻¹).val * t.val.1, (u⁻¹).val * t.val.2.1, (u⁻¹).val * t.val.2.2.2), by
            have eq := scale (u⁻¹).val t.val.1 t.val.2.1 t.val.2.2.1 t.val.2.2.2
            have uz : u.val = t.val.2.2.1 := IsUnit.unit_spec _
            rw [← uz, u.inv_mul] at eq; rw [eq, uz, t.prop.2, mul_zero]⟩),
      invFun := fun ⟨u, t⟩ =>
        ⟨(u.val * t.val.1, u.val * t.val.2.1, u.val, u.val * t.val.2.2),
          Or.inr (Or.inr (Or.inl u.isUnit)), by
          simpa only [mul_one, t.prop, mul_zero] using
            scale u.val t.val.1 t.val.2.1 1 t.val.2.2⟩,
      left_inv := by
        rintro ⟨⟨x, y, z, w⟩, pr, eq⟩; apply Subtype.ext
        let u := norm ⟨(x, y, z, w), pr, eq⟩; have uz : u.val = z := IsUnit.unit_spec _
        change
          (u.val * ((u⁻¹).val * x), u.val * ((u⁻¹).val * y), u.val,
              u.val * ((u⁻¹).val * w)) =
            _
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, u.mul_inv, one_mul, one_mul, one_mul,
          uz],
      right_inv := by
        rintro ⟨u, t⟩; apply Prod.ext
        · apply Units.ext; exact IsUnit.unit_spec _
        · apply Subtype.ext; change _ = t.val
          congr 1; simp [norm, ← mul_assoc] }
  rw [Nat.card_congr e, Nat.card_prod, chartCount, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_three]
  rw [show 3 * (j + 3) - 1 = j + 2 + 2 * (j + 3) by omega, pow_add]; ring

private abbrev form {K : Type*} [CommRing K] (v : Fin 4 → K) :=
  F (v 0) (v 1) (v 2) (v 3)

private abbrev hasPoint (K : Type*) [Field K] :=
  ∃ v : Fin 4 → K, v ≠ 0 ∧ form v = 0

private lemma quadraticSecant {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (rk : finrank ℚ K = 2) : hasPoint K → hasPoint ℚ := by
  classical
  rintro ⟨v, nv, hv⟩; by_contra no
  obtain ⟨i, ni⟩ : ∃ i, v i ≠ 0 := by by_contra! h; exact nv (funext h)
  let w (j : Fin 4) := v j / v i; have wi : w i = 1 := div_self ni
  have hw : form w = 0 := by dsimp [w, form, F] at hv ⊢; field_simp; linear_combination hv
  let P := Field.powerBasisOfFiniteOfSeparable ℚ K
  have dim : P.dim = 2 := P.finrank.symm.trans rk
  let B := P.basis.reindex (finCongr dim)
  have bp (j : Fin 2) : B j = P.gen ^ j.val := by simp [B]
  let a (j : Fin 4) := B.repr (w j) 0; let b (j : Fin 4) := B.repr (w j) 1
  have wj (j : Fin 4) : w j = (algebraMap ℚ K (a j)) + (algebraMap ℚ K (b j)) * P.gen :=
    by simpa [Fin.sum_univ_two, bp, Algebra.smul_def, a, b] using (B.sum_repr (w j)).symm
  have one : B 0 = 1 := by simp [bp]
  have aa : a i = 1 := by simp [a, wi, ← one]
  have bb : b i = 0 := by simp [b, wi, ← one]
  have fb : form b ≠ 0 := by
    intro zero; by_cases bz : b = 0
    · have inQ (j : Fin 4) : w j = (algebraMap ℚ K (a j)) := by rw [wj, bz]; simp
      apply no; refine ⟨a, fun z => one_ne_zero (aa.symm.trans (congrFun z i)), ?_⟩
      apply (algebraMap ℚ K).injective
      simp only [form, F, map_add, map_mul, map_ofNat, map_pow, map_zero]
      change
        F (algebraMap ℚ K (a 0)) (algebraMap ℚ K (a 1)) (algebraMap ℚ K (a 2))
            (algebraMap ℚ K (a 3)) =
          0
      rw [← inQ 0, ← inQ 1, ← inQ 2, ← inQ 3]; exact hw
    · exact no ⟨b, bz, zero⟩
  let l (j : Fin 4) : ℚ[X] := C (a j) + C (b j) * X; let f := form l
  have val : aeval P.gen f = 0 := by
    simp only [f, form, F, l, map_add, map_mul, map_ofNat, map_pow, aeval_C, aeval_X]
    change
      F ((algebraMap ℚ K (a 0)) + (algebraMap ℚ K (b 0)) * P.gen)
          ((algebraMap ℚ K (a 1)) + (algebraMap ℚ K (b 1)) * P.gen)
          ((algebraMap ℚ K (a 2)) + (algebraMap ℚ K (b 2)) * P.gen)
          ((algebraMap ℚ K (a 3)) + (algebraMap ℚ K (b 3)) * P.gen) =
        0
    rw [← wj 0, ← wj 1, ← wj 2, ← wj 3]; exact hw
  let cf (j : Fin 4) (s : ℕ) : ℚ :=
    match s with
    | 0 => (a j) ^ 3
    | 1 => 3 * (a j) ^ 2 * b j
    | 2 => 3 * a j * (b j) ^ 2
    | _ => (b j) ^ 3
  let mix (s : ℕ) : ℚ := 5 * cf 0 s + 9 * cf 1 s + 10 * cf 2 s + 12 * cf 3 s
  have expands :
    f = C (form b) * X ^ 3 + C (mix 2) * X ^ 2 + C (mix 1) * X + C (form a) := by
    apply Polynomial.funext; intro t; dsimp [f, form, F, l, mix, cf]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]; ring
  have fd : f.natDegree = 3 := by rw [expands]; compute_degree!
  have fn : f ≠ 0 := by intro h; simp [h] at fd
  obtain ⟨g, e⟩ := minpoly.dvd ℚ P.gen val
  have mn : (minpoly ℚ P.gen).natDegree = 2 := P.natDegree_minpoly.trans dim
  have gn : g ≠ 0 := fun h => fn (by rw [e, h, mul_zero])
  have deg := natDegree_mul (minpoly.ne_zero P.isIntegral_gen) gn
  rw [← e, fd, mn] at deg; obtain ⟨t, rt⟩ := g.exists_root_of_natDegree_eq_one (by omega)
  have vf : f.eval t = 0 := by rw [e, eval_mul, rt.eq_zero, mul_zero]
  let u (j : Fin 4) := a j + b j * t; apply no; refine ⟨u, fun h => ?_, ?_⟩
  · have eq := congrFun h i; change a i + b i * t = 0 at eq
    rw [aa, bb, zero_mul, add_zero] at eq; exact one_ne_zero eq
  · simpa only [f, form, F, l, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat,
      u] using vf

private noncomputable abbrev cub : ℚ[X] :=
  X ^ 3 - C 2

private lemma cubIrr : Irreducible cub := by
  let f : ℤ[X] := X ^ 3 - C 2; have mon : f.Monic := monic_X_pow_sub_C _ (by decide)
  have nd : f.natDegree = 3 := natDegree_X_pow_sub_C _
  have e : f.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
    refine ⟨by rw [mon.leadingCoeff, Ideal.mem_span_singleton]; decide, ?_, ?_⟩
    · intro n hn; rw [nd] at hn
      interval_cases n <;> norm_num [f, Ideal.mem_span_singleton, coeff_sub, coeff_X_pow]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num [f, coeff_sub, coeff_X_pow]
  simpa [cub, f, map_ofNat] using
    (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
      (e.irreducible
        ((Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr (by norm_num))
        mon.isPrimitive (by omega))

private instance casselsRadicalIrreducible : Fact (Irreducible cub) :=
  ⟨cubIrr⟩

private lemma leastDegree (no : ¬hasPoint ℚ) :
    (∀ (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K],
        hasPoint K → 3 ≤ finrank ℚ K) ∧
      (∃ (K : Type) (_f : Field K) (_a : Algebra ℚ K) (_d : FiniteDimensional ℚ K),
        finrank ℚ K = 3 ∧ hasPoint K) := by
  constructor
  · intro K _ _ _ h; have pos := Module.finrank_pos (R := ℚ) (M := K); by_contra! lt
    rcases (show finrank ℚ K = 1 ∨ finrank ℚ K = 2 by omega) with d | d
    · have sur := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp d
      obtain ⟨v, n, eq⟩ := h; choose a ha using fun i => sur.2 (v i); apply no
      refine ⟨a, fun z => n (by funext i; rw [← ha, z]; simp), ?_⟩
      apply (algebraMap ℚ K).injective
      simpa only [form, F, map_add, map_mul, map_pow, map_ofNat, map_zero, ha] using eq
    · exact no (quadraticSecant d h)
  · let K := AdjoinRoot cub; let pb := AdjoinRoot.powerBasis cubIrr.ne_zero
    have eq : (AdjoinRoot.root cub) ^ 3 = 2 := by
      have h := AdjoinRoot.eval₂_root cub
      simpa [cub, sub_eq_zero] using h
    refine
      ⟨K, inferInstance, inferInstance, Module.Finite.of_basis pb.basis,
        pb.finrank.trans
          (by rw [AdjoinRoot.powerBasis_dim]; exact natDegree_X_pow_sub_C _),
        ![AdjoinRoot.root cub, 0, -1, 0], ?_, ?_⟩
    · intro z; have h := congrFun z (2 : Fin 4); norm_num at h
    · norm_num [form, F, eq]

private abbrev coef (i : Fin 4) : ℕ :=
  ![5, 9, 10, 12] i

private lemma sumForm {K : Type*} [CommRing K] (v : Fin 4 → K) :
    ∑ i, (coef i : K) * v i ^ 3 = form v := by
  simp [coef, form, F, Fin.sum_univ_succ, add_assoc]

private lemma seedTwo :
    ∃ v : Fin 4 → ZMod 2, form v = 0 ∧ ∃ i, (3 * (coef i : ZMod 2) * v i ^ 2) ≠ 0 :=
  ⟨![1, 1, 0, 0], by decide, 0, by decide⟩

private lemma seedFive :
    ∃ v : Fin 4 → ZMod 5, form v = 0 ∧ ∃ i, (3 * (coef i : ZMod 5) * v i ^ 2) ≠ 0 :=
  ⟨![0, 3, 0, 1], by decide, 1, by decide⟩

private lemma localSeed (p : ℕ) [hp : Fact p.Prime] (p3 : p ≠ 3) :
    ∃ v : Fin 4 → ZMod p, form v = 0 ∧ ∃ i, (3 * (coef i : ZMod p) * v i ^ 2) ≠ 0 := by
  classical
  by_cases pp : p = 2 ∨ p = 5
  · rcases pp with rfl | rfl
    · exact seedTwo
    · exact seedFive
  let k := ZMod p
  let f : MvPolynomial (Fin 4) k :=
    ∑ i : Fin 4, MvPolynomial.C (coef i : k) * (MvPolynomial.X i) ^ 3
  have bd : f.totalDegree ≤ 3 := by
    let term (i : Fin 4) : MvPolynomial (Fin 4) k :=
      MvPolynomial.C (coef i : k) * (MvPolynomial.X i) ^ 3
    have all (i : Fin 4) : (term i).totalDegree ≤ 3 :=
      (MvPolynomial.totalDegree_mul ..).trans
        (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow])
    change (∑ i : Fin 4, term i).totalDegree ≤ 3; rw [Fin.sum_univ_four]
    exact
      (MvPolynomial.totalDegree_add ..).trans
        (max_le
          ((MvPolynomial.totalDegree_add ..).trans
            (max_le ((MvPolynomial.totalDegree_add ..).trans (max_le (all 0) (all 1)))
              (all 2)))
          (all 3))
  have val (v : Fin 4 → k) : MvPolynomial.eval v f = form v := by
    simp [f, MvPolynomial.eval_mul, sumForm]
  have dvd := char_dvd_card_solutions p (f := f) (by rw [Fintype.card_fin]; omega)
  let S := { v : Fin 4 → k // MvPolynomial.eval v f = 0 }
  have ex : ∃ v : S, v.val ≠ 0 := by
    by_contra! h
    have sub : Subsingleton S := ⟨fun x y => Subtype.ext ((h x).trans (h y).symm)⟩
    have ne : Nonempty S := ⟨⟨0, by rw [val]; simp [form, F]⟩⟩
    have one : Nat.card S = 1 := Nat.card_eq_one_iff_unique.mpr ⟨sub, ne⟩
    change p ∣ Fintype.card S at dvd; rw [← Nat.card_eq_fintype_card, one] at dvd
    exact hp.out.not_dvd_one dvd
  obtain ⟨v, ne⟩ := ex
  obtain ⟨i, hi⟩ : ∃ i, v.val i ≠ 0 := by by_contra! z; exact ne (funext z)
  have n2 : ¬p ∣ 2 := fun h =>
    pp (Or.inl ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h))
  have n3 : ¬p ∣ 3 := fun h =>
    p3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h)
  have n5 : ¬p ∣ 5 := fun h =>
    pp (Or.inr ((Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 5)).mp h))
  have nc : ¬p ∣ coef i := by
    fin_cases i <;> dsimp [coef] <;>
      first
      | exact n5
      | exact fun h => (hp.out.dvd_mul.mp (show p ∣ 3 * 3 from h)).elim n3 n3
      | exact fun h => (hp.out.dvd_mul.mp (show p ∣ 2 * 5 from h)).elim n2 n5
      |
        exact fun h =>
          (hp.out.dvd_mul.mp (show p ∣ 2 * (2 * 3) from h)).elim n2
            (fun t => (hp.out.dvd_mul.mp t).elim n2 n3)
  exact
    ⟨v.val, (val _).symm.trans v.prop, i,
      mul_ne_zero
        (mul_ne_zero ((ZMod.natCast_eq_zero_iff 3 p).not.mpr n3)
          ((ZMod.natCast_eq_zero_iff ..).not.mpr nc))
        (pow_ne_zero _ hi)⟩

private lemma threePoint : hasPoint ℚ_[3] := by
  let g : ℤ_[3][X] := 5 * X ^ 3 + 22
  have test : ‖aeval (1 : ℤ_[3]) g‖ < ‖aeval (1 : ℤ_[3]) g.derivative‖ ^ 2 := by
    have v : aeval (1 : ℤ_[3]) g = 3 ^ 3 := by norm_num [g, map_ofNat]
    have d : aeval (1 : ℤ_[3]) g.derivative = 3 * 5 := by
      norm_num [g, derivative_add, derivative_mul, map_ofNat]
    have u : IsUnit (5 : ℤ_[3]) := by
      rw [PadicInt.isUnit_iff]
      exact
        le_antisymm (PadicInt.norm_le_one _)
          (not_lt.mp fun h =>
            (by decide : ¬(3 : ℤ) ∣ 5) ((PadicInt.norm_int_lt_one_iff_dvd 5).mp h))
    rw [v, d, norm_pow, norm_mul, PadicInt.isUnit_iff.mp u, mul_one,
      show ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ from PadicInt.norm_p]
    norm_num
  obtain ⟨a, ha, _⟩ := hensels_lemma test
  have e : 5 * a ^ 3 + 22 = 0 := by simpa [g, map_ofNat] using ha
  refine ⟨![(a : ℚ_[3]), 0, 1, 1], ?_, ?_⟩
  · intro h; exact one_ne_zero (congrFun h (2 : Fin 4))
  · have eq := congrArg (fun t : ℤ_[3] => (t : ℚ_[3])) e
    change 5 * (a : ℚ_[3]) ^ 3 + 22 = 0 at eq; dsimp [form, F]; linear_combination eq

private lemma localPoint (p : ℕ) [hp : Fact p.Prime] : hasPoint ℚ_[p] := by
  by_cases three : p = 3
  · subst p; exact threePoint
  obtain ⟨v, hv, i, hi⟩ := localSeed p three; let a (j : Fin 4) : ℤ_[p] := (v j).val
  let π : ℤ_[p] →+* ZMod p := PadicInt.toZMod
  have red (j) : π (a j) = v j := by simp only [a, map_natCast, ZMod.natCast_zmod_val]
  let C₀ : ℤ_[p] := ∑ j ∈ Finset.univ.erase i, (coef j : ℤ_[p]) * (a j) ^ 3
  let g : ℤ_[p][X] := C (coef i : ℤ_[p]) * X ^ 3 + C C₀
  have eval (x : ℤ_[p]) : aeval x g = (coef i : ℤ_[p]) * x ^ 3 + C₀ := by simp [g]
  have der (x : ℤ_[p]) : aeval x g.derivative = 3 * (coef i : ℤ_[p]) * x ^ 2 := by
    simp [g, derivative_add, derivative_mul, map_ofNat]; ring
  have h0 : π (aeval (a i) g) = 0 := by
    rw [eval]
    change π ((coef i : ℤ_[p]) * (a i) ^ 3 + ∑ j ∈ Finset.univ.erase i, _) = 0
    rw [Finset.add_sum_erase _ (fun j => (coef j : ℤ_[p]) * (a j) ^ 3)
        (Finset.mem_univ i),
      map_sum]
    simpa only [map_mul, map_natCast, map_pow, red, sumForm] using hv
  have hn : π (aeval (a i) g.derivative) ≠ 0 := by
    rw [der, map_mul, map_mul, map_ofNat, map_natCast, map_pow, red]; exact hi
  have unit (x : ℤ_[p]) : IsUnit x ↔ π x ≠ 0 := by
    change _ ↔ x ∉ RingHom.ker π
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]; exact not_not.symm
  have ed := PadicInt.isUnit_iff.mp ((unit _).mpr hn)
  have es := PadicInt.not_isUnit_iff.mp (fun u => (unit _).mp u h0)
  obtain ⟨r, hr, hclose, _⟩ :=
    hensels_lemma
      (show ‖aeval (a i) g‖ < ‖aeval (a i) g.derivative‖ ^ 2 from by rwa [ed, one_pow])
  let b := Function.update a i r
  have h : ∑ j, (coef j : ℤ_[p]) * (b j) ^ 3 = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; convert hr using 1; rw [eval]
    simp only [b, Function.update_self]; congr 1; apply Finset.sum_congr rfl; intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have close : ‖r - a i‖ < 1 := by rwa [ed] at hclose
  have zr : π r = π (a i) := by
    apply sub_eq_zero.mp; rw [← map_sub]; by_contra z
    have eq := PadicInt.isUnit_iff.mp ((unit _).mpr z); linarith
  refine ⟨fun j => (b j : ℚ_[p]), ?_, ?_⟩
  · intro z; have rr : (r : ℚ_[p]) = 0 := by simpa [b] using congrFun z i
    have r0 := PadicInt.coe_eq_zero.mp rr; rw [r0, map_zero, red] at zr
    exact hi (by rw [← zr]; ring)
  · rw [sumForm] at h; exact congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) h

private lemma smallCounts :
    Nat.card { v : Quad (ZMod 3) // solution 3 v } = 26 ∧
      Nat.card { v : Quad (ZMod 9) // solution 9 v } = 648 := by
  have u3 (x : ZMod 3) : IsUnit x ↔ x ≠ 0 := isUnit_iff_ne_zero
  have u9 (x : ZMod 9) : IsUnit x ↔ d3 x ≠ 0 := by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x; rw [map_natCast]
    exact
      (ZMod.isUnit_natCast_iff_not_dvd_pow (d := 2) Nat.prime_three (by decide)).trans
        (ZMod.natCast_eq_zero_iff ..).not.symm
  simp only [solution, prim, u3, u9, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

/-- **Primitive local counts and the first point degree on the Cassels–Guy cubic.**
For $5x^3+9y^3+10z^3+12w^3=0$, the numbers of primitive coordinate quadruples
modulo three and nine are 26 and 648. Modulo $3^k$ for $k\ge3$ the count is
$2\cdot3^{3k-1}$. On every such solution $z$ is a unit and $w$ reduces to the
same nonzero residue as $z$ modulo three. With these two residues fixed compatibly,
every choice of $y,z,w$ admits exactly three choices of $x$. Scaling to $z=1$
gives exactly $3^{2k}$ projective residue classes. The cubic has a point over the
reals and over every field of $p$-adic numbers.

Assume the Cassels–Guy cubic has no rational point. Then its least closed-point
degree is three: a quadratic point and its conjugate would give a rational point
by the secant construction, while adjoining a cube root of two gives a point of
degree three. The nonexistence hypothesis is used only for the least-degree
conclusion, not for the local results. This is not a claim about the gcd of all
point degrees.

Source: Bjorn Poonen, [*Rational Points on Varieties*](https://math.mit.edu/~poonen/papers/Qpoints.pdf),
§9.4.9, p. 284, and Exercise 9.7(a), p. 289. The exact congruence counts and the
least-degree conclusion are deductions. -/
public theorem cassels_guy_cubic_three_adic_counts_and_least_point_degree :
    let f {K : Type} [CommRing K] (x y z w : K) :=
      5 * x ^ 3 + 9 * y ^ 3 + 10 * z ^ 3 + 12 * w ^ 3
    let P (K : Type) [Field K] := ∃ v : Fin 4 → K, v ≠ 0 ∧ f (v 0) (v 1) (v 2) (v 3) = 0
    let N (m : ℕ) :=
      Nat.card
        { v : ZMod m × ZMod m × ZMod m × ZMod m //
          (IsUnit v.1 ∨ IsUnit v.2.1 ∨ IsUnit v.2.2.1 ∨ IsUnit v.2.2.2) ∧
            f v.1 v.2.1 v.2.2.1 v.2.2.2 = 0 }
    N 3 = 26 ∧
      N 9 = 648 ∧
        (∀ j : ℕ,
            let k := j + 3
            let A := ZMod (3 ^ k)
            let π : A →+* ZMod 3 := ZMod.castHom (dvd_pow_self 3 (by omega : k ≠ 0)) _
            N (3 ^ k) = 2 * 3 ^ (3 * k - 1) ∧
              Nat.card { v : A × A × A // f v.1 v.2.1 1 v.2.2 = 0 } = 3 ^ (2 * k) ∧
                (∀ x y z w : A,
                    (IsUnit x ∨ IsUnit y ∨ IsUnit z ∨ IsUnit w) →
                      f x y z w = 0 → π z ≠ 0 ∧ π w = π z) ∧
                  (∀ y z w : A,
                    π z ≠ 0 → π w = π z → Nat.card { x : A // f x y z w = 0 } = 3)) ∧
          P ℝ ∧
            (∀ p : ℕ, [Fact p.Prime] → P ℚ_[p]) ∧
              (¬P ℚ →
                (∀ (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K],
                    P K → 3 ≤ Module.finrank ℚ K) ∧
                  ∃ (K : Type) (_f : Field K) (_a : Algebra ℚ K) (_d :
                    FiniteDimensional ℚ K), Module.finrank ℚ K = 3 ∧ P K) := by
  intro f P N
  refine
    ⟨smallCounts.1, smallCounts.2, fun j =>
      ⟨primitiveCount j, chartCount j, fun _ _ _ _ => primitiveHigh, fun y z w =>
        targetCube y z w⟩,
      ?_, localPoint, leastDegree⟩
  obtain ⟨a, _, eq⟩ :=
    intermediate_value_Icc (a := (-2 : ℝ)) (b := 0) (f := fun t : ℝ => 5 * t ^ 3 + 10)
      (by norm_num) (by fun_prop)
      (show (0 : ℝ) ∈ Set.Icc (5 * (-2 : ℝ) ^ 3 + 10) (5 * 0 ^ 3 + 10) by
        constructor <;> norm_num)
  refine ⟨![a, 0, 1, 0], fun h => one_ne_zero (congrFun h (2 : Fin 4)), ?_⟩; dsimp [f]
  linear_combination eq


end CubicSurface
