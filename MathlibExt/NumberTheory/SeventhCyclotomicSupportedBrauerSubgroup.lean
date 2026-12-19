/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BrauerCoefficients
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Relative Brauer classes supported at two, three, seven and infinity
-/

namespace IsCyclotomicExtension.Rat
open Polynomial NumberField Module AlgebraicGeometry.BrauerCoefficients
private instance relativeSevenPrime : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private noncomputable abbrev L :=
  CyclotomicField 7 ℚ

private local instance supportedSeventhCyclotomic : IsCyclotomicExtension { 7 } ℚ L :=
  CyclotomicField.isCyclotomicExtension 7 ℚ

private noncomputable abbrev ζ : L :=
  zeta 7 ℚ L

private def threeU : (ZMod 7)ˣ :=
  ZMod.unitOfCoprime 3 (by decide)

private noncomputable abbrev gal : Gal(L/ℚ) ≃* (ZMod 7)ˣ :=
  autEquivPow L (cyclotomic.irreducible_rat (by decide : 0 < 7))

private def exponent (x : ZMod 7) : ℕ :=
  ![0, 0, 2, 1, 4, 5, 3] ⟨x.val, x.val_lt⟩

private lemma powers (x : ZMod 7) (hx : x ≠ 0) : (3 : ZMod 7) ^ exponent x = x :=
  (show ∀ x : ZMod 7, x ≠ 0 → (3 : ZMod 7) ^ exponent x = x by decide +kernel) x hx

private abbrev U :=
  ℚˣ

private noncomputable def num (n : ℕ) (hn : n ≠ 0) : U :=
  Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn)

private lemma cycloData :
    IsPrimitiveRoot ζ 7 ∧
      Module.finrank ℚ L = 6 ∧
        orderOf (gal.symm threeU) = 6 ∧
          gal.symm threeU ζ = ζ ^ 3 ∧ Algebra.norm ℚ (1 - ζ) = 7 := by
  have irr := cyclotomic.irreducible_rat (by decide : 0 < 7)
  have degree : Module.finrank ℚ L = 6 :=
    (IsCyclotomicExtension.finrank L irr).trans (by decide)
  have ord : orderOf threeU = 6 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel); intro l hp h
    have le := Nat.le_of_dvd (by decide : 0 < 6) h
    interval_cases l <;> norm_num at * <;> decide +kernel
  have norm := (zeta_spec 7 ℚ L).norm_sub_one_of_prime_ne_two' (K := ℚ) irr (by decide)
  refine
    ⟨zeta_spec 7 ℚ L, degree,
      (orderOf_injective gal.symm.toMonoidHom gal.symm.injective threeU).trans ord,
      autEquivPow_symm_apply_zeta L irr threeU, ?_⟩
  rw [show 1 - ζ = (-1 : L) * (ζ - 1) by ring, map_mul, norm,
    show (-1 : L) = algebraMap ℚ L (-1) by
  simp, Algebra.norm_algebraMap, degree]
  norm_num

private abbrev Pr :=
  Nat.Primes

private abbrev V :=
  Option Pr

private def p₂ : Pr :=
  ⟨2, by decide⟩

private def p₃ : Pr :=
  ⟨3, by decide⟩

private def p₇ : Pr :=
  ⟨7, by decide⟩

private def places : Finset V :=
  {some p₂, some p₃, none, some p₇}

private abbrev T :=
  AddCircle (1 : ℚ)

private noncomputable abbrev frac (d : ℕ) : T :=
  ((1 / (d : ℚ) : ℚ) : T)

private instance seventhPeriodPositive : Fact (0 < (1 : ℚ)) :=
  ⟨by norm_num⟩

private noncomputable def circle (d : ℕ) (hd : 0 < d) : ZMod d →+ T :=
  let f := zmultiplesHom T (frac d)
  ZMod.lift d
    ⟨f, by
      change (d : ℤ) • frac d = 0; apply addOrderOf_dvd_iff_zsmul_eq_zero.mp
      rw [AddCircle.addOrderOf_period_div hd]⟩

private lemma circleCast (d : ℕ) (hd : 0 < d) (n : ℤ) :
    circle d hd (n : ZMod d) = n • frac d :=
  ZMod.lift_castAddHom ..

private lemma cinj (d : ℕ) (hd : 0 < d) : Function.Injective (circle d hd) := by
  intro a b h; obtain ⟨i, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective b
  rw [← sub_eq_zero, ← map_sub, ← Int.cast_sub, circleCast, ←
    addOrderOf_dvd_iff_zsmul_eq_zero, AddCircle.addOrderOf_period_div hd] at h
  rw [← sub_eq_zero, ← Int.cast_sub]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h

private lemma valAtPrime (p q : Pr) :
    padicValRat p.val (q.val : ℚ) = if p = q then 1 else 0 := by
  by_cases eq : p = q
  · subst q; rw [ite_eq_left rfl, padicValRat.self p.property.one_lt]
  · have nd : ¬p.val ∣ q.val := fun dv =>
      eq (Subtype.ext ((q.property.dvd_iff_eq p.property.ne_one).mp dv).symm)
    rw [ite_eq_right eq, padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd nd,
      Int.natCast_zero]

private lemma valNegativeOne (p : Pr) : padicValRat p.val (-1) = 0 := by
  change padicValRat p.val ((-1 : ℤ) : ℚ) = 0; rw [padicValRat.of_int]; simp [padicValInt]

private noncomputable def tuple (m n s : ℤ) : V →₀ T :=
  let a := m • frac 3
  let b := n • frac 6
  let c := s • frac 2
  Finsupp.single (some p₂) a + Finsupp.single (some p₃) b + Finsupp.single none c +
    Finsupp.single (some p₇) (-(a + b + c))

private lemma tupleVal (m n s : ℤ) :
    tuple m n s (some p₂) = m • frac 3 ∧
      tuple m n s (some p₃) = n • frac 6 ∧
        tuple m n s none = s • frac 2 ∧
          tuple m n s (some p₇) = -(m • frac 3 + n • frac 6 + s • frac 2) :=
  by simp +decide [tuple]

private lemma tupleSum (m n s : ℤ) : (tuple m n s).sum (fun _ v => v) = 0 := by
  simp only [tuple,
    Finsupp.sum_add_index' (h := fun (_ : V) (x : T) => x) (fun _ => rfl)
        (fun _ _ _ => rfl),
    Finsupp.sum_single_index (h := fun (_ : V) (x : T) => x) rfl, add_neg_cancel]

private lemma withoutSeven {f g : V →₀ T} (hf : f.sum (fun _ v => v) = 0)
    (hg : g.sum (fun _ v => v) = 0) (h : ∀ v : V, v ≠ some p₇ → f v = g v) : f = g := by
  let v := some p₇
  have eq : f = Finsupp.single v (f v - g v) + g := by
    ext a; by_cases e : a = v
    · simp [e]
    · simpa [e] using h a e
  have ext := congrArg (fun x : V →₀ T => x.sum (fun _ v => v)) eq
  rw [hf, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl), hg, add_zero] at ext
  rw [eq, sub_eq_zero.mpr (sub_eq_zero.mp ext.symm), Finsupp.single_zero, zero_add]

private abbrev A :=
  Additive U

private noncomputable abbrev n₂ : U :=
  num 2 (by decide)

private noncomputable abbrev n₃ : U :=
  num 3 (by decide)

private noncomputable abbrev n₇ : U :=
  num 7 (by decide)

private noncomputable def param (m n s k : ℤ) : U :=
  n₂ ^ m * n₃ ^ n * (-1) ^ s * n₇ ^ k

private lemma paramAdd (m n s k : ℤ) :
    Additive.ofMul (param m n s k) =
      m • Additive.ofMul n₂ + n • Additive.ofMul n₃ + s • Additive.ofMul (-1 : U) +
        k • Additive.ofMul n₇ :=
  rfl

private abbrev D :=
  ZMod 3 × ZMod 6 × ZMod 2

private noncomputable abbrev N : Subgroup U :=
  (Units.map (Algebra.norm ℚ (S := L))).range

private lemma sevenNorm : n₇ ∈ N := by
  have ne : 1 - ζ ≠ 0 := sub_ne_zero.mpr ((zeta_spec 7 ℚ L).ne_one (by decide)).symm
  exact ⟨Units.mk0 (1 - ζ) ne, Units.ext cycloData.2.2.2.2⟩

private noncomputable def supported {B : Type*} [AddCommGroup B] (v : B →+ V →₀ T) :
    AddSubgroup B where
  carrier := {b | ∀ w ∉ places, v b w = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb w hw => by
    rw [map_add, Finsupp.add_apply, ha w hw, hb w hw, add_zero]
  neg_mem' := fun {a} ha w hw => by rw [map_neg, Finsupp.neg_apply, ha w hw, neg_zero]

private noncomputable def coords {B : Type*} [AddCommGroup B] (v : B →+ V →₀ T) :
    B →+ (T × T × T) :=
  let atV (x : V) : B →+ T := (Finsupp.applyAddHom x).comp v
  (atV (some p₂)).prod ((atV (some p₃)).prod (atV none))

private lemma coordInj {B : Type*} [AddCommGroup B] (v : B →+ V →₀ T)
    (vi : Function.Injective v) (sum : ∀ x, (v x).sum (fun _ t => t) = 0) :
    Function.Injective ((coords v).comp (supported v).subtype) := by
  intro x y eq; apply Subtype.ext; apply vi; apply withoutSeven (sum _) (sum _)
  intro w hs
  by_cases mem : w ∈ places
  · have z : w = some p₂ ∨ w = some p₃ ∨ w = none := by simpa [places, hs] using mem
    rcases z with rfl | rfl | rfl
    · exact congrArg Prod.fst eq
    · exact congrArg (fun t : T × T × T => t.2.1) eq
    · exact congrArg (fun t : T × T × T => t.2.2) eq
  · exact (x.property w mem).trans (y.property w mem).symm

private lemma coordTuple {B : Type*} [AddCommGroup B] {v : B →+ V →₀ T} {c : A →+ B}
    {m n s k : ℤ} (eq : v (c (Additive.ofMul (param m n s k))) = tuple m n s) :
    c (Additive.ofMul (param m n s k)) ∈ supported v ∧
      coords v (c (Additive.ofMul (param m n s k))) =
        (m • frac 3, n • frac 6, s • frac 2) := by
  constructor
  · intro w hw; rw [eq]
    have neq : w ≠ some p₂ ∧ w ≠ some p₃ ∧ w ≠ none ∧ w ≠ some p₇ := by
      simpa [places] using hw
    rcases neq with ⟨a, b, c, d⟩; simp [tuple, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]
  · change (v _ (some p₂), v _ (some p₃), v _ none) = _; rw [eq]
    obtain ⟨a, b, c, -⟩ := tupleVal m n s; rw [a, b, c]

private lemma unitImages {B : Type*} [AddCommGroup B] (c : A →+ B) (v : B →+ V →₀ T)
    (sum : ∀ x, (v x).sum (fun _ t => t) = 0)
    (atFin :
      ∀ (q : Pr),
        q.val ≠ 7 →
          ∀ u : U,
            v (c (Additive.ofMul u)) (some q) =
              (padicValRat q.val u.val * exponent (q.val : ZMod 7)) • frac 6)
    (atReal : ∀ u : U, v (c (Additive.ofMul u)) none = if u.val < 0 then frac 2 else 0) :
    ∀ m n s k : ℤ, v (c (Additive.ofMul (param m n s k))) = tuple m n s := by
  have frac2 : (2 : ℤ) • frac 6 = frac 3 := by
    rw [frac, ← AddCircle.coe_zsmul]; congr 1
    norm_num [zsmul_eq_mul]
  have gen (q : Pr) (neq : q.val ≠ 7) (r : Pr) :
    v (c (Additive.ofMul (num r.val r.property.ne_zero))) (some q) =
      if q = r then (exponent (q.val : ZMod 7) : ℤ) • frac 6 else 0 := by
    rw [atFin q neq]; change (padicValRat q.val (r.val : ℚ) * _) • frac 6 = _
    rw [valAtPrime]; split_ifs <;> simp
  intro m n s k; apply withoutSeven (sum _) (tupleSum ..); intro w h
  rw [paramAdd, map_add, map_add, map_add, map_add, map_add, map_add, map_zsmul,
    map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
  simp only [Finsupp.add_apply, Finsupp.smul_apply]
  cases w with
  | none =>
    rw [atReal, atReal, atReal, atReal]
    norm_num [n₂, n₃, n₇, num, (tupleVal m n s).2.2.1]
  | some q =>
    have ne : q.val ≠ 7 := fun eq => h (congrArg some (Subtype.ext eq))
    have hn : q ≠ p₇ := fun eq => ne (congrArg Subtype.val eq)
    have neg : v (c (Additive.ofMul (-1 : U))) (some q) = 0 := by
      rw [atFin q ne]
      change (padicValRat q.val (-1) * _) • frac 6 = 0
      rw [valNegativeOne, zero_mul, zero_smul]
    rw [show n₂ = num p₂.val p₂.property.ne_zero from rfl,
      show n₃ = num p₃.val p₃.property.ne_zero from rfl,
      show n₇ = num p₇.val p₇.property.ne_zero from rfl, gen q ne, gen q ne, gen q ne,
      neg, ite_eq_right hn]
    simp only [smul_zero, add_zero]
    by_cases eq : q = p₂
    · subst q
      rw [(tupleVal m n s).1, ite_eq_left rfl, ite_eq_right (by decide : p₂ ≠ p₃),
        smul_zero, add_zero, show exponent (p₂.val : ZMod 7) = 2 by decide,
        Nat.cast_ofNat, frac2]
    · rw [ite_eq_right eq, smul_zero, zero_add]; by_cases h₃ : q = p₃
      · subst q
        rw [ite_eq_left rfl, show exponent (p₃.val : ZMod 7) = 1 by decide, Nat.cast_one,
          one_smul, (tupleVal m n s).2.1]
      · rw [ite_eq_right h₃, smul_zero]; simp [tuple, Ne.symm eq, Ne.symm h₃, Ne.symm hn]

private noncomputable def register : D →+ T × T × T
    where
  toFun
    d :=
    (circle 3 (by decide) d.1, circle 6 (by decide) d.2.1, circle 2 (by decide) d.2.2)
  map_zero' := Prod.ext (map_zero _) (Prod.ext (map_zero _) (map_zero _))
  map_add' x y := Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (map_add _ _ _))

private lemma regInj : Function.Injective register := fun _ _ h =>
  Prod.ext (cinj 3 (by decide) (congrArg Prod.fst h))
    (Prod.ext (cinj 6 (by decide) (congrArg (fun t : T × T × T => t.2.1) h))
      (cinj 2 (by decide) (congrArg (fun t : T × T × T => t.2.2) h)))

private lemma regInt (m n s : ℤ) :
    register ((m : ZMod 3), (n : ZMod 6), (s : ZMod 2)) =
      (m • frac 3, n • frac 6, s • frac 2) :=
  Prod.ext (circleCast ..) (Prod.ext (circleCast ..) (circleCast ..))

private lemma torsionCounts :
    Nat.card D = 36 ∧ Nat.card { x : D // addOrderOf x = 6 } = 24 := by
  have all (x : D) : 6 • x = 0 := (by decide +kernel : ∀ x : D, 6 • x = 0) x
  have iff (x : D) : addOrderOf x = 6 ↔ 2 • x ≠ 0 ∧ 3 • x ≠ 0 := by
    have h := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (all x); constructor
    · intro eq; constructor
      · intro z
        have h := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (show (2 : ℕ) • x = 0 from z)
        rw [eq] at h; omega
      · intro z
        have h := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (show (3 : ℕ) • x = 0 from z)
        rw [eq] at h; omega
    · rintro ⟨a, b⟩
      have ha : ¬addOrderOf x ∣ 2 := fun q => a (addOrderOf_dvd_iff_nsmul_eq_zero.mp q)
      have hb : ¬addOrderOf x ∣ 3 := fun q => b (addOrderOf_dvd_iff_nsmul_eq_zero.mp q)
      have le := Nat.le_of_dvd (by decide : 0 < 6) h
      interval_cases v : addOrderOf x <;> simp_all
  refine
    ⟨by rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, Nat.card_zmod],
      ?_⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight iff), Nat.card_eq_fintype_card]
  decide +kernel

private lemma model {B : Type*} [AddCommGroup B] (c : A →+ B)
    (sur : Function.Surjective c) (v : B →+ V →₀ T) (vi : Function.Injective v)
    (sum : ∀ x, (v x).sum (fun _ t => t) = 0)
    (atFin :
      ∀ (q : Pr),
        q.val ≠ 7 →
          ∀ u : U,
            v (c (Additive.ofMul u)) (some q) =
              (padicValRat q.val u.val * exponent (q.val : ZMod 7)) • frac 6)
    (atReal : ∀ u : U, v (c (Additive.ofMul u)) none = if u.val < 0 then frac 2 else 0) :
    ∃ e : D ≃+ supported v,
      ∀ m n s k : ℤ,
        (e ((m : ZMod 3), (n : ZMod 6), (s : ZMod 2))).val =
          c (Additive.ofMul (param m n s k)) := by
  classical
  let S := supported v; let f : S →+ (T × T × T) := (coords v).comp S.subtype
  have inj : Function.Injective f := coordInj v vi sum
  have info (m n s k : ℤ) :=
    coordTuple (c := c) (v := v) (unitImages c v sum atFin atReal m n s k)
  have lifts (d : D) : ∃ x : S, f x = register d := by
    obtain ⟨a, b, z⟩ := d
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective b
    obtain ⟨s, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨⟨_, (info m n s 0).1⟩, (info m n s 0).2.trans (regInt ..).symm⟩
  choose l hl using lifts
  let g : D →+ S :=
    { toFun := l,
      map_zero' := inj ((hl 0).trans (register.map_zero.trans f.map_zero.symm)),
      map_add' := fun a b => inj (by rw [hl, register.map_add, f.map_add, hl, hl]) }
  have bi : Function.Bijective g := by
    constructor
    · intro a b h; apply regInj; rw [← hl, ← hl]; exact congrArg f h
    · intro x; obtain ⟨a, ha⟩ := sur x.val; let u := a.toMul
      let m := padicValRat 2 u.val; let n := padicValRat 3 u.val
      let s : ℤ := if u.val < 0 then 1 else 0
      refine ⟨((m : ZMod 3), (n : ZMod 6), (s : ZMod 2)), inj ?_⟩
      change f (l _) = coords v x.val; rw [hl, regInt, ← ha]
      change
        _ =
          (v (c (Additive.ofMul u)) (some p₂), v (c (Additive.ofMul u)) (some p₃),
            v (c (Additive.ofMul u)) none)
      rw [atFin p₂ (by decide), atFin p₃ (by decide), atReal]
      change
        _ =
          ((m * (exponent (2 : ZMod 7) : ℤ)) • frac 6,
            (n * (exponent (3 : ZMod 7) : ℤ)) • frac 6, if u.val < 0 then frac 2 else 0)
      rw [show exponent (2 : ZMod 7) = 2 by decide,
        show exponent (3 : ZMod 7) = 1 by
      decide, Nat.cast_one, mul_one, mul_smul]
      have half : (2 : ℤ) • frac 6 = frac 3 := by
        rw [frac, ← AddCircle.coe_zsmul]
        congr 1; norm_num [zsmul_eq_mul]
      rw [show (↑(2 : ℕ) : ℤ) • frac 6 = frac 3 from half]
      by_cases neg : u.val < 0 <;> simp [s, neg]
  refine ⟨AddEquiv.ofBijective g bi, ?_⟩; intro m n s k
  let x : S := ⟨_, (info m n s k).1⟩
  have eq : l ((m : ZMod 3), (n : ZMod 6), (s : ZMod 2)) = x :=
    inj ((hl _).trans ((regInt m n s).trans (info m n s k).2.symm))
  exact congrArg Subtype.val eq

private lemma normTest {B : Type*} [AddCommGroup B] (c : A →+ B)
    (ker : c.ker = N.toAddSubgroup) {v : B →+ V →₀ T} (e : D ≃+ supported v)
    (ev :
      ∀ m n s k : ℤ,
        (e ((m : ZMod 3), (n : ZMod 6), (s : ZMod 2))).val =
          c (Additive.ofMul (param m n s k)))
    (m n s k : ℤ) : param m n s k ∈ N ↔ 3 ∣ m ∧ 6 ∣ n ∧ 2 ∣ s := by
  change Additive.ofMul (param m n s k) ∈ N.toAddSubgroup ↔ _
  rw [← ker, AddMonoidHom.mem_ker, ← ev]
  change (e ((m : ZMod 3), (n : ZMod 6), (s : ZMod 2))).val = 0 ↔ _
  rw [show (0 : B) = (0 : supported v).val from rfl, Subtype.val_inj, ← e.map_zero,
    e.injective.eq_iff]
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl

private lemma sixCount {B : Type*} [AddCommGroup B] (e : D ≃+ B) :
    Nat.card B = 36 ∧ Nat.card { x : B // addOrderOf x = 6 } = 24 := by
  have h : ∀ x : D, (addOrderOf x = 6) ↔ addOrderOf (e x) = 6 := by
    intro x
    exact
      (congrArg (fun n : ℕ => n = 6)
          (addOrderOf_injective e.toAddMonoidHom e.injective x).symm).to_iff
  exact
    ⟨(Nat.card_congr e.symm.toEquiv).trans torsionCounts.1,
      (Nat.card_congr (e.toEquiv.subtypeEquiv h).symm).trans torsionCounts.2⟩

/-- **Relative Brauer classes supported at two, three, seven and infinity.**
In the seventh cyclotomic field fix the generator of the Galois group sending a primitive
seventh root of unity to its cube. We take as inputs the cyclic-algebra correspondence
(onto the kernel of Brauer restriction, with field norms exactly its kernel), injectivity
and the sum-zero law of the local invariants, the arithmetic Frobenius valuation formula
at every finite prime other than seven, and the sign formula at the real place. No local
formula at seven or enumeration of the supported classes is assumed.

The classes with no other nonzero invariants form a group of order 36, with independent
generators given by the parameters 2, 3 and −1 of orders three, six and two. Exactly 24
classes have order six. For a parameter with respective integer exponents m, n, s and an
arbitrary power of seven, its invariants at two, three and infinity are m/3, n/6 and s/2
modulo one; the invariant at seven is minus their sum. The parameter is a global norm
exactly when three divides m, six divides n and s is even. Seven itself is the norm of one
minus the primitive seventh root.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, Chapter VII, Example 8.2, pp. 221–222, and Chapter VIII, Example 4.4, p. 241.
The support restriction, coordinates, representatives and count are derived here. -/
public theorem seventh_cyclotomic_supported_brauer_subgroup :
    let L := CyclotomicField 7 ℚ
    let _seventhRelativeCyclotomic : IsCyclotomicExtension { 7 } ℚ L :=
      CyclotomicField.isCyclotomicExtension 7 ℚ
    let ζ := IsCyclotomicExtension.zeta 7 ℚ L
    let U := ℚˣ
    let P := Nat.Primes
    let V := Option P
    let T := AddCircle (1 : ℚ)
    let D := ZMod 3 × ZMod 6 × ZMod 2
    let v₂ : V := some ⟨2, by decide⟩
    let v₃ : V := some ⟨3, by decide⟩
    let v₇ : V := some ⟨7, by decide⟩
    let two : U := Units.mk0 2 (by norm_num)
    let three : U := Units.mk0 3 (by norm_num)
    let seven : U := Units.mk0 7 (by norm_num)
    let u (m n s k : ℤ) : U := two ^ m * three ^ n * (-1) ^ s * seven ^ k
    let N : Subgroup U := (Units.map (Algebra.norm ℚ (S := L))).range
    let frac (d : ℕ) : T := ((1 / (d : ℚ) : ℚ) : T)
    let log (i : ZMod 7) : ℕ := ![0, 0, 2, 1, 4, 5, 3] ⟨i.val, i.val_lt⟩
    (∃ σ : Gal(L/ℚ), orderOf σ = 6 ∧ σ ζ = ζ ^ 3) ∧
      Module.finrank ℚ L = 6 ∧
        Algebra.norm ℚ (1 - ζ) = 7 ∧
          seven ∈ N ∧
            (∀ i : ZMod 7, i ≠ 0 → (3 : ZMod 7) ^ log i = i) ∧
              ∀ (r : Br ℚ →+ Br L) (C : Additive U →+ r.ker) (inv : r.ker →+ V →₀ T),
                Function.Surjective C →
                  C.ker = N.toAddSubgroup →
                    Function.Injective inv →
                      (∀ x, (inv x).sum (fun _ v => v) = 0) →
                        (∀ (q : P),
                            q.val ≠ 7 →
                              ∀ a : U,
                                inv (C (Additive.ofMul a)) (some q) =
                                  (padicValRat q.val a.val * log (q.val : ZMod 7)) •
                                    frac 6) →
                          (∀ a : U,
                              inv (C (Additive.ofMul a)) none =
                                if a.val < 0 then frac 2 else 0) →
                            ∃ S : AddSubgroup r.ker,
                              (∀ x,
                                  x ∈ S ↔
                                    ∀ w : V,
                                      w ∉ ({ v₂, v₃, none, v₇ } : Finset V) →
                                        inv x w = 0) ∧
                                Nat.card S = 36 ∧
                                  Nat.card { x : S // addOrderOf x = 6 } = 24 ∧
                                    ∃ e : D ≃+ S,
                                      ∀ m n s k : ℤ,
                                        (e
                                                ((m : ZMod 3), (n : ZMod 6),
                                                  (s : ZMod 2))).val =
                                            C (Additive.ofMul (u m n s k)) ∧
                                          inv (C (Additive.ofMul (u m n s k))) =
                                              Finsupp.single v₂ (m • frac 3) +
                                                    Finsupp.single v₃ (n • frac 6) +
                                                  Finsupp.single none (s • frac 2) +
                                                Finsupp.single v₇
                                                  (-(m • frac 3 + n • frac 6 +
                                                      s • frac 2)) ∧
                                            (u m n s k ∈ N ↔ 3 ∣ m ∧ 6 ∣ n ∧ 2 ∣ s) := by
  intro L₀ _seventhRelativeCyclotomic ζ₀ U₀ P₀ V₀ T₀ D₀ v₂ v₃ v₇ two three seven u N₀
    frac₀ log
  obtain ⟨-, deg, ord, ζa, norm⟩ := cycloData
  refine ⟨⟨gal.symm threeU, ord, ζa⟩, deg, norm, sevenNorm, powers, ?_⟩
  intro r C inv sur ker inj sum atFin atReal
  obtain ⟨e, ev⟩ := model C sur inv inj sum atFin atReal
  obtain ⟨size, six⟩ := sixCount e
  exact
    ⟨supported inv, fun _ => Iff.rfl, size, six, e, fun m n s k =>
      ⟨ev .., unitImages C inv sum atFin atReal .., normTest C ker e ev ..⟩⟩


end IsCyclotomicExtension.Rat
