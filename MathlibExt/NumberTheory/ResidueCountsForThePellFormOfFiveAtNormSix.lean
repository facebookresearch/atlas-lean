/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! # Residue counts for the Pell form of five at norm six -/
namespace MetaMathlibExt
namespace PellSixCounts
open Finset
private abbrev P {T : Type*} [CommRing T] (v : T × T) : Prop :=
  v.1 ^ 2 - 5 * v.2 ^ 2 = 6

private abbrev S (m : ℕ) :=
  { v : ZMod m × ZMod m // P v }

private noncomputable abbrev C (m : ℕ) :=
  Nat.card (S m)

private lemma ringP {T U : Type*} [CommRing T] [CommRing U] (f : T →+* U) {a b : T}
    (H : a ^ 2 - 5 * b ^ 2 = 6) : f a ^ 2 - 5 * f b ^ 2 = 6 := by
  simpa only [map_sub, map_pow, map_mul, map_ofNat] using congrArg f H

private def mult {m n : ℕ} (h : m.Coprime n) : S (m * n) ≃ S m × S n := by
  let e := ZMod.chineseRemainder h
  let f : ZMod (m * n) × ZMod (m * n) ≃ (ZMod m × ZMod m) × (ZMod n × ZMod n) :=
    (e.toEquiv.prodCongr e.toEquiv).trans (Equiv.prodProdProdComm ..)
  refine
    (f.subtypeEquiv (p := P) (q := fun v ↦ P v.1 ∧ P v.2) ?_).trans
      (Equiv.subtypeProdEquivProd ..)
  intro ⟨a, b⟩;
  change
    (a ^ 2 - 5 * b ^ 2 = 6) ↔
      (e a).1 ^ 2 - 5 * (e b).1 ^ 2 = 6 ∧ (e a).2 ^ 2 - 5 * (e b).2 ^ 2 = 6
  rw [← e.injective.eq_iff];
  simp only [map_sub, map_mul, map_pow, map_ofNat, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_mul, Prod.snd_mul];
  rfl

private lemma cmul {m n : ℕ} (h : m.Coprime n) : C (m * n) = C m * C n :=
  (Nat.card_congr (mult h)).trans (Nat.card_prod ..)

private abbrev F (p : ℕ) :=
  ZMod p

private abbrev sol {p : ℕ} (f : F p → F p) :=
  { v : F p × F p // v.2 ^ 2 = f v.1 }

private lemma cnt {p : ℕ} [Fact p.Prime] (h : p ≠ 2) (f : F p → F p) :
    (Nat.card (sol f) : ℤ) = ∑ y : F p, (quadraticChar (F p) (f y) + 1) := by
  classical
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun y x : F p ↦ x ^ 2 = f y)),
    Nat.card_sigma, Nat.cast_sum];
  apply sum_congr rfl; intro y _
  convert quadraticChar_card_sqrts (F := F p) (by rwa [ZMod.ringChar_zmod_n]) (f y) using 1;
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 2; ext x; simp

private def hyp {p : ℕ} [Fact p.Prime] (h : p ≠ 2) (b : F p) (B : b ≠ 0) :
    sol (fun y ↦ y ^ 2 + b) ≃ (F p)ˣ := by
  have two : (2 : F p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n]);
  let f (v : sol (fun y : F p ↦ y ^ 2 + b)) : (F p)ˣ :=
    Units.mk0 (v.val.2 - v.val.1)
      (by
        intro Z; have V := v.prop; rw [sub_eq_zero.mp Z] at V;
        exact B (by linear_combination -V))
  let g (t : (F p)ˣ) : sol (fun y : F p ↦ y ^ 2 + b) :=
    ⟨((b / (t : F p) - t) / 2, (b / (t : F p) + t) / 2), by
      change ((b / (t : F p) + t) / 2) ^ 2 = ((b / (t : F p) - t) / 2) ^ 2 + b;
      field_simp; ring⟩
  refine ⟨f, g, ?_, ?_⟩
  · rintro ⟨⟨y, x⟩, H⟩; change x ^ 2 = y ^ 2 + b at H;
    have n : x - y ≠ 0 := fun z ↦ B (by rw [sub_eq_zero.mp z] at H; linear_combination -H);
    apply Subtype.ext;
    apply Prod.ext <;> dsimp [f, g] <;> field_simp <;>
      first
      | linear_combination 3 * H
      | linear_combination -H
  · intro u; apply Units.ext; dsimp [f, g]; field_simp; ring

private lemma goodPrime {p : ℕ} [Fact p.Prime] (H : p ≠ 2) (A : (5 : F p) ≠ 0)
    (B : (6 : F p) ≠ 0) : (C p : ℤ) = (p : ℤ) - legendreSym p 5 := by
  classical
  let b : F p := 6 / 5; have b0 : b ≠ 0 := div_ne_zero B A
  have count := cnt H (fun y : F p ↦ y ^ 2 + b);
  rw [Nat.card_congr (hyp H b b0), Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card,
    Nat.cast_sub (Fact.out (p := p.Prime)).one_le, Nat.cast_one] at count
  simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at count
  have J : ∑ y : F p, quadraticChar (F p) (y ^ 2 + b) = -1 := by linarith
  let e : S p ≃ sol (fun y : F p ↦ 5 * y ^ 2 + 6) :=
    (Equiv.prodComm ..).subtypeEquiv fun v ↦ by
      change (v.1 ^ 2 - 5 * v.2 ^ 2 = 6) ↔ v.1 ^ 2 = 5 * v.2 ^ 2 + 6;
      constructor <;> intro V <;> linear_combination V
  rw [C, Nat.card_congr e, cnt H];
  simp_rw [show ∀ y : F p, 5 * y ^ 2 + 6 = 5 * (y ^ 2 + b) by intro y; dsimp [b]; field_simp,
    map_mul];
  rw [sum_add_distrib, ← mul_sum, J]; simp [legendreSym]; ring

private lemma five : C 5 = 10 := by
  rw [C, Nat.card_eq_fintype_card, Fintype.card_subtype];
  decide +kernel

private lemma bad {p : ℕ} (h : p = 2 ∨ p = 3) (e : ℕ) : C (p ^ (e + 2)) = 0 := by
  have D : p ^ 2 ∣ p ^ (e + 2) := pow_dvd_pow p (by omega);
  let f := ZMod.castHom D (ZMod (p ^ 2));
  have empty : IsEmpty (S (p ^ 2)) := by rcases h with rfl | rfl <;> exact ⟨by decide +kernel⟩
  have : IsEmpty (S (p ^ (e + 2))) :=
    ⟨fun x ↦ empty.false (⟨(f x.val.1, f x.val.2), ringP f x.prop⟩ : S (p ^ 2))⟩;
  exact Nat.card_of_isEmpty

private abbrev pair (m : ℕ) :=
  ZMod m × ZMod m

private def dig (p n : ℕ) [NeZero p] [NeZero n] : ZMod p × ZMod n ≃ ZMod (p * n) :=
  (((ZMod.finEquiv p).symm.toEquiv.prodCongr (ZMod.finEquiv n).symm.toEquiv).trans
        finProdFinEquiv).trans
    (ZMod.finEquiv _).toEquiv

private lemma digval (p n : ℕ) [NeZero p] [NeZero n] (a : ZMod p) (x : ZMod n) :
    (dig p n (a, x)).val = x.val + n * a.val := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ p =>
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      exact finProdFinEquiv_apply_val ((ZMod.finEquiv _).symm a, (ZMod.finEquiv _).symm x)

private def liftPair (p n : ℕ) [NeZero p] [NeZero n] : pair n × pair p ≃ pair (p * n) :=
  (Equiv.prodComm ..).trans
    ((Equiv.prodProdProdComm ..).trans ((dig p n).prodCongr (dig p n)))

private def delta {m : ℕ} (x : pair m) : ℤ :=
  (x.1.val : ℤ) ^ 2 - 5 * (x.2.val : ℤ) ^ 2 - 6

private lemma div_iff {m : ℕ} [NeZero m] (x : pair m) : P x ↔ (m : ℤ) ∣ delta x := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [P, delta, sub_eq_zero]

private def lin {p n : ℕ} (x : pair n) (a : pair p) : ℤ :=
  2 * x.1.val * (a.1.val : ℤ) - 10 * x.2.val * (a.2.val : ℤ)

private lemma delta_lift {p n : ℕ} [NeZero p] [NeZero n] (x : pair n) (a : pair p) :
    delta (liftPair p n (x, a)) =
      delta x + n * lin x a + (n : ℤ) ^ 2 * ((a.1.val : ℤ) ^ 2 - 5 * (a.2.val : ℤ) ^ 2) := by
  change ((dig p n (a.1, x.1)).val : ℤ) ^ 2 - 5 * ((dig p n (a.2, x.2)).val : ℤ) ^ 2 - 6 = _;
  rw [digval, digval]; push_cast; dsimp [delta, lin]; ring

private lemma lift_base {p n : ℕ} [NeZero p] [NeZero n] (x : pair n) (a : pair p)
    (h : P (liftPair p n (x, a))) : P x := by
  rw [div_iff, delta_lift] at h; rw [div_iff];
  obtain ⟨z, Z⟩ := h; push_cast at Z;
  use p * z - lin x a - (n : ℤ) * ((a.1.val : ℤ) ^ 2 - 5 * (a.2.val : ℤ) ^ 2);
  linear_combination Z

private lemma lift_iff {p n : ℕ} [NeZero p] [NeZero n] (D : p ∣ n) (x : pair n) (hx : P x)
    (a : pair p) :
    P (liftPair p n (x, a)) ↔
      ((delta x / n : ℤ) : F p) + 2 * (x.1.val : F p) * a.1 - 10 * (x.2.val : F p) * a.2 =
        0 := by
  have H := (div_iff x).mp hx; let d := delta x / (n : ℤ);
  have eq : delta x = (n : ℤ) * d := (Int.mul_ediv_cancel' H).symm
  have m : (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast D
  have E :
    ((d + lin x a : ℤ) : F p) =
      ((delta x / n : ℤ) : F p) + 2 * (x.1.val : F p) * a.1 - 10 * (x.2.val : F p) * a.2 :=
    by dsimp [lin, d]; push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  rw [← E, ZMod.intCast_zmod_eq_zero_iff_dvd, div_iff, delta_lift, eq]; push_cast
  let w : ℤ := (a.1.val : ℤ) ^ 2 - 5 * (a.2.val : ℤ) ^ 2
  change (p : ℤ) * n ∣ n * d + n * lin x a + (n : ℤ) ^ 2 * w ↔ (p : ℤ) ∣ d + lin x a
  rw [mul_comm (p : ℤ),
    show (n : ℤ) * d + n * lin x a + (n : ℤ) ^ 2 * w = n * (d + lin x a + n * w) by ring,
    Int.mul_dvd_mul_iff_left (by exact_mod_cast NeZero.ne n),
    dvd_add_left (dvd_mul_of_dvd_left m w)]

private lemma linearCount {p : ℕ} [Fact p.Prime] (d a b : F p) (non : a ≠ 0 ∨ b ≠ 0) :
    Nat.card { v : pair p // d + a * v.1 - b * v.2 = 0 } = p := by
  rcases non with A | B
  · let e : { v : pair p // d + a * v.1 - b * v.2 = 0 } ≃ F p :=
      { toFun := fun v ↦ v.val.2,
        invFun := fun t ↦ ⟨((b * t - d) / a, t), by dsimp; field_simp; ring⟩,
        left_inv := by
          rintro ⟨⟨x, y⟩, H⟩; apply Subtype.ext;
          change ((b * y - d) / a, y) = (x, y); congr 1; apply (div_eq_iff A).mpr;
          linear_combination -H,
        right_inv := fun _ ↦ rfl };
    exact (Nat.card_congr e).trans (Nat.card_zmod p)
  · let e : { v : pair p // d + a * v.1 - b * v.2 = 0 } ≃ F p :=
      { toFun := fun v ↦ v.val.1,
        invFun := fun t ↦ ⟨(t, (d + a * t) / b), by dsimp; field_simp; ring⟩,
        left_inv := by
          rintro ⟨⟨x, y⟩, H⟩; apply Subtype.ext;
          change (x, (d + a * x) / b) = (x, y); congr 1; apply (div_eq_iff B).mpr;
          linear_combination H,
        right_inv := fun _ ↦ rfl };
    exact (Nat.card_congr e).trans (Nat.card_zmod p)

private lemma step {p n : ℕ} [Fact p.Prime] [NeZero n] (D : p ∣ n) (gt : 3 < p) :
    C (p * n) = C n * p := by
  classical
  have A : (2 : F p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have b6 : (6 : F p) ≠ 0 := by
    change ((6 : ℕ) : F p) ≠ 0;
    rw [ne_eq, ZMod.natCast_eq_zero_iff]; intro h; have P : Nat.Prime p := Fact.out;
    have T := Nat.le_of_dvd (by decide) h; interval_cases p <;> norm_num at *
  let good (x : pair n) (w : pair p) : Prop := P (liftPair p n (x, w))
  let e : S (p * n) ≃ (x : pair n) × { w : pair p // good x w } :=
    ((liftPair p n).symm.subtypeEquiv fun v ↦ by
          change P v ↔ P ((liftPair p n) ((liftPair p n).symm v));
          rw [Equiv.apply_symm_apply]).trans
      (Equiv.subtypeProdEquivSigmaSubtype good)
  have fibres (x : pair n) : Nat.card { w : pair p // good x w } = if P x then p else 0 := by
    split_ifs with X
    · have h :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
          (((show (p : ℤ) ∣ n by exact_mod_cast D)).trans ((div_iff x).mp X));
      change ((delta x : ℤ) : F p) = 0 at h; dsimp [delta] at h; push_cast at h
      have n : 2 * (x.1.val : F p) ≠ 0 ∨ 10 * (x.2.val : F p) ≠ 0 := by
        by_contra! H; have z : ((x.1.val : F p)) = 0 := (mul_eq_zero.mp H.1).resolve_left A;
        rw [z, zero_pow (by decide)] at h
        have o : 2 * (5 * (x.2.val : F p)) = 0 := by linear_combination H.2
        have h5 : 5 * (x.2.val : F p) = 0 := (mul_eq_zero.mp o).resolve_left A; apply b6;
        linear_combination -h - h5 * (x.2.val : F p)
      exact
        (Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ lift_iff D x X w)).trans
          (linearCount _ _ _ n)
    · have : IsEmpty { w : pair p // good x w } := ⟨fun w ↦ X (lift_base x w.val w.prop)⟩;
      exact Nat.card_of_isEmpty
  rw [C, Nat.card_congr e, Nat.card_sigma]; simp_rw [fibres]; rw [← Finset.sum_filter];
  simp [C, Nat.card_eq_fintype_card, Fintype.card_subtype]

private def weight (p e : ℕ) : ℕ :=
  if p = 2 then (if e = 1 then 2 else 0)
  else
    if p = 3 then (if e = 1 then 1 else 0)
    else if p = 5 then 2 * 5 ^ e else p ^ (e - 1) * ((p : ℤ) - jacobiSym 5 p).toNat

private lemma localC {p : ℕ} (P : p.Prime) (e : ℕ) : C (p ^ (e + 1)) = weight p (e + 1) := by
  have : Fact p.Prime := ⟨P⟩
  by_cases H : p = 2
  · subst p;
    cases e with
    | zero =>
      rw [pow_one]; change Nat.card (S 2) = 2
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
    | succ e => exact bad (Or.inl rfl) e
  by_cases H' : p = 3
  · subst p;
    cases e with
    | zero =>
      rw [pow_one]; change Nat.card (S 3) = 1
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
    | succ e => exact bad (Or.inr rfl) e
  have gt : 3 < p := by have := P.two_le; omega
  have powCount : C (p ^ (e + 1)) = p ^ e * C p := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ' p (e + 1), step (dvd_pow_self _ (by omega)) gt, ih, pow_succ p e]; ring
  rw [powCount]; by_cases H5 : p = 5
  · subst p; rw [five]; simp [weight, pow_succ]; ring
  · have n5 : (5 : F p) ≠ 0 := by
      change ((5 : ℕ) : F p) ≠ 0;
      rw [ne_eq, ZMod.natCast_eq_zero_iff]; intro d;
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp d with h | h <;> omega
    have n6 : (6 : F p) ≠ 0 := by
      change ((6 : ℕ) : F p) ≠ 0;
      rw [ne_eq, ZMod.natCast_eq_zero_iff]; intro d; have b := Nat.le_of_dvd (by decide) d;
      interval_cases p <;> norm_num at *
    have A := congrArg Int.toNat (goodPrime H n5 n6);
    rw [jacobiSym.legendreSym.to_jacobiSym] at A; simp only [Int.toNat_natCast] at A;
    simp only [weight, H, H', H5, ite_false, Nat.add_sub_cancel, A]

private lemma global (m : ℕ) (M : 0 < m) :
    C m = ∏ p ∈ m.primeFactors, weight p (m.factorization p) := by
  let af : ArithmeticFunction ℕ :=
    { toFun := fun n ↦ if n = 0 then 0 else C n, map_zero' := by simp }
  have mlt : af.IsMultiplicative := by
    constructor
    · change (if (1 : ℕ) = 0 then 0 else C 1) = 1; simp only [one_ne_zero, ite_false];
      rw [C, Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
    · intro a b cp;
      change
        (if a * b = 0 then 0 else C (a * b)) =
          (if a = 0 then 0 else C a) * (if b = 0 then 0 else C b);
      by_cases A : a = 0 <;> by_cases B : b = 0 <;> simp [A, B, cmul cp]
  have E := mlt.multiplicative_factorization af M.ne';
  rw [Nat.prod_factorization_eq_prod_primeFactors] at E;
  change (if m = 0 then 0 else C m) = _ at E; rw [ite_eq_right M.ne'] at E; rw [E];
  apply Finset.prod_congr rfl; intro p hp; have P := Nat.prime_of_mem_primeFactors hp;
  have e : 0 < m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp);
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero e.ne';
  change (if p ^ m.factorization p = 0 then 0 else C (p ^ m.factorization p)) = _;
  rw [ite_eq_right (pow_ne_zero _ P.ne_zero), hk, localC P]

private lemma existsIff (m : ℕ) (M : 0 < m) : Nonempty (S m) ↔ ¬4 ∣ m ∧ ¬9 ∣ m := by
  have : NeZero m := ⟨M.ne'⟩;
  rw [show Nonempty (S m) ↔ 0 < C m from
      ⟨fun H ↦ Nat.card_pos_iff.mpr ⟨H, inferInstance⟩, fun H ↦ (Nat.card_pos_iff.mp H).1⟩];
  change 0 < C m ↔ _; rw [global m M, Nat.pos_iff_ne_zero, Finset.prod_ne_zero_iff];
  simp_rw [← Nat.pos_iff_ne_zero];
  have test (p : ℕ) (P : p.Prime) : p ^ 2 ∣ m ↔ 2 ≤ m.factorization p :=
    P.pow_dvd_iff_le_factorization M.ne'
  constructor
  · intro h; constructor
    · intro D;
      have A : 2 ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by decide, (by decide : 2 ∣ 4).trans D, M.ne'⟩;
      have B := h 2 A; have V : 2 ≤ m.factorization 2 := (test 2 (by decide)).mp D;
      simp [weight, show m.factorization 2 ≠ 1 by omega] at B
    · intro D;
      have A : 3 ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by decide, (by decide : 3 ∣ 9).trans D, M.ne'⟩;
      have B := h 3 A; have V : 2 ≤ m.factorization 3 := (test 3 (by decide)).mp D;
      simp [weight, show m.factorization 3 ≠ 1 by omega] at B
  · rintro ⟨h4, h9⟩ p hp; have P := Nat.prime_of_mem_primeFactors hp;
    have e : 0 < m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    by_cases h : p = 2
    · subst p; have d := (test 2 (by decide)).not.mp h4;
      simp [weight, show m.factorization 2 = 1 by omega]
    by_cases H : p = 3
    · subst p; have d : ¬2 ≤ m.factorization 3 := (test 3 (by decide)).not.mp h9;
      simp [weight, show m.factorization 3 = 1 by omega]
    by_cases F : p = 5
    · subst p; simp [weight]
    simp only [weight, h, H, F, ite_false]; apply Nat.mul_pos (pow_pos P.pos _);
    have t := jacobiSym.trichotomy 5 p; have := P.two_le; omega

end PellSixCounts
open PellSixCounts Finset

/-- **Solution counts for the Pell form of five at norm six.**

For every positive modulus $m$, the number of ordered residue pairs satisfying
$x^2-5y^2=6$ is the product of the counts at its exact prime powers. At $2$ and $3$ the
counts are two and one, respectively; higher powers of either prime give zero. At $5^e$
the count is $2\cdot5^e$. At every other $p^e$ it is $p^{e-1}(p-(5/p))$, with $(5/p)$
the Legendre symbol. Thus solutions exist exactly when neither four nor nine divides $m$.

Source: Keith Conrad, [Pell’s Equation, I](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn1.pdf#page=8),
Example 6.3, rules out integer solutions using reduction at three. The second obstruction
and the counts at every modulus follow from a finite-field count and a linear lifting step. -/
public theorem residue_counts_pell_form_five_norm_six (m : ℕ) (M : 0 < m) :
    let V := { z : ZMod m × ZMod m // z.1 ^ 2 - 5 * z.2 ^ 2 = 6 }
    (Nat.card V =
        ∏ p ∈ m.primeFactors,
          let e := m.factorization p;
          if p = 2 then (if e = 1 then 2 else 0)
          else
            if p = 3 then (if e = 1 then 1 else 0)
            else if p = 5 then 2 * 5 ^ e else p ^ (e - 1) * ((p : ℤ) - jacobiSym 5 p).toNat) ∧
      (Nonempty V ↔ ¬4 ∣ m ∧ ¬9 ∣ m) :=
  ⟨global m M, existsIff m M⟩

end MetaMathlibExt
