/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib

/-! # First integral layer in a discriminant quotient -/

namespace MetaMathlibExt

open PowerSeries Finset

private abbrev P :=
  PowerSeries ℤ

private noncomputable def table (p n : ℕ) : ℤ :=
  if n = 0 then 0
  else
    if n % p = 0 then (if p = 2 then 1 else 0)
    else (-1 : ℤ) ^ (n % p) * (p.choose (n % p) / p : ℕ)

private theorem coeff_poly (p n : ℕ) :
    coeff n ((1 - X) ^ p : P) = (-1 : ℤ) ^ n * p.choose n := by
  have h : ((1 - X) ^ p : P) = rescale (-1) ((1 + X) ^ p : P) := by simp [sub_eq_add_neg]
  have eq : ((1 + X) ^ p : P) = (↑((1 + Polynomial.X) ^ p : Polynomial ℤ) : P) := by simp
  rw [h, coeff_rescale, eq, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

private theorem ctimes (k n : ℕ) (W : P) : coeff n ((k : P) * W) = (k : ℤ) * coeff n W := by
  rw [← map_natCast (PowerSeries.C (R := ℤ)) k, coeff_C_mul]

private theorem table_diff (p n : ℕ) [Fact p.Prime] :
    (p : ℤ) * (table p n - (if p ≤ n then table p (n - p) else 0)) =
      (-1 : ℤ) ^ n * p.choose n - ((if n = 0 then 1 else 0) - (if n = p then 1 else 0)) := by
  have hp := Fact.out (p := p.Prime)
  rcases lt_trichotomy n p with hn | rfl | hn
  · rw [ite_eq_right hn.not_ge, ite_eq_right hn.ne]
    by_cases h0 : n = 0
    · subst n; simp [table]
    · have dv := Nat.mul_div_cancel' (hp.dvd_choose_self h0 hn)
      simp only [table, h0, ite_false, Nat.mod_eq_of_lt hn, sub_zero]
      rw [show (p : ℤ) * ((-1) ^ n * ↑(p.choose n / p)) = (-1) ^ n * ↑(p * (p.choose n / p))
          by push_cast; ring,
        dv]
  · by_cases e : n = 2
    · subst n; decide +kernel
    · have odd := hp.odd_of_ne_two e
      simp [table, hp.ne_zero, e, odd.neg_one_pow]
  · have e : n % p = (n - p) % p := by
      conv_lhs => rw [← Nat.sub_add_cancel hn.le, Nat.add_mod_right]
    simp [table, hn.le, hn.ne', Nat.ne_of_gt (lt_trans hp.pos hn), Nat.sub_ne_zero_of_lt hn,
      e, Nat.choose_eq_zero_of_lt hn]

private noncomputable def firstUnit (k : ℕ) (hk : k ≠ 0) : Pˣ :=
  (isUnit_iff_constantCoeff.mpr (by simp [map_sub, map_pow, hk]) :
      IsUnit (1 - X ^ k : P)).unit

private theorem valU (k : ℕ) (hk : k ≠ 0) : (firstUnit k hk : P) = 1 - X ^ k :=
  IsUnit.unit_spec _

private noncomputable def B (p : ℕ) : P :=
  mk (table p)

private noncomputable def ratio (p : ℕ) [Fact p.Prime] : Pˣ :=
  firstUnit 1 one_ne_zero ^ p / firstUnit p (Fact.out (p := p.Prime)).ne_zero

private theorem local_ratio (p : ℕ) [Fact p.Prime] : (ratio p : P) = 1 + (p : P) * B p := by
  have hp := Fact.out (p := p.Prime)
  apply (firstUnit p hp.ne_zero).isUnit.mul_right_cancel
  change ((firstUnit 1 _ ^ p / firstUnit p _ : Pˣ) : P) * (firstUnit p _ : P) = _
  rw [← Units.val_mul, div_mul_cancel, Units.val_pow_eq_pow_val, valU, valU, pow_one]
  rw [add_mul, one_mul, mul_assoc, mul_sub, mul_one]
  ext n
  have H := table_diff p n
  rw [coeff_poly, map_add, ctimes];
  simp only [map_sub, coeff_mul_X_pow', coeff_X_pow, coeff_one]
  simpa only [B, coeff_mk, eq_comm (a := 0)] using
    (show (-1 : ℤ) ^ n * p.choose n = _ by linear_combination -H)

private theorem binres (p k : ℕ) [Fact p.Prime] (hk : k < p) :
    ((p - 1).choose k : ZMod p) = (-1) ^ k := by
  have hp := Fact.out (p := p.Prime)
  induction k with
  | zero => simp
  | succ k
    ih =>
    have Z := (ZMod.natCast_eq_zero_iff _ p).mpr (hp.dvd_choose_self (Nat.succ_ne_zero _) hk)
    have E := Nat.choose_succ_succ (p - 1) k
    simp only [Nat.succ_eq_add_one, Nat.sub_one_add_one hp.ne_zero] at E
    rw [E, Nat.cast_add, ih (by omega)] at Z
    rw [pow_succ]; linear_combination Z

private theorem tab_res (p n : ℕ) [Fact p.Prime] (hn : ¬p ∣ n) :
    (table p n : ZMod p) = -(n : ZMod p)⁻¹ := by
  have hp := Fact.out (p := p.Prime)
  have nr : n % p ≠ 0 := fun q ↦ hn (Nat.dvd_of_mod_eq_zero q)
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero nr
  have K : k + 1 < p := by simpa only [hk] using Nat.mod_lt n hp.pos
  have dv := Nat.mul_div_cancel' (hp.dvd_choose_self (Nat.succ_ne_zero k) K)
  have mul := Nat.add_one_mul_choose_eq (p - 1) k
  rw [Nat.sub_one_add_one hp.ne_zero] at mul
  have id : (p.choose (k + 1) / p) * (k + 1) = (p - 1).choose k := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos; rw [← mul_assoc, dv, mul]
  have F : (n : ZMod p) = ((k + 1 : ℕ) : ZMod p) :=
    (ZMod.natCast_mod n p).symm.trans (congrArg (Nat.cast : ℕ → ZMod p) hk)
  have ne := (ZMod.natCast_eq_zero_iff n p).not.mpr hn
  apply (mul_left_inj' ne).mp
  rw [table, ite_eq_right n0, ite_eq_right nr, hk];
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [neg_mul, inv_mul_cancel₀ ne, F]
  have W :
    (↑(p.choose (k + 1) / p) : ZMod p) * ((k + 1 : ℕ) : ZMod p) =
      ((p - 1).choose k : ZMod p) :=
    by simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) id
  rw [mul_assoc, W, binres p k (by omega), ← pow_add]
  exact (show Odd (k + 1 + k) from ⟨k, by omega⟩).neg_one_pow

private theorem cubic_remainder {A : Type*} [CommRing A] (x : A) (k : ℕ) :
    ∃ z : A, (1 + x) ^ k = 1 + k * x + (k.choose 2 : A) * x ^ 2 + x ^ 3 * z := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨z, h⟩ := ih; use (k.choose 2 : A) + z + x * z
    rw [pow_succ, h, Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring

private theorem step {A : Type*} [CommRing A] (p s : ℕ) [Fact p.Prime] (hs : 0 < s)
    (ok : 2 ≤ s ∨ 2 < p) (x : A) :
    ∃ z : A, (1 + (p : A) ^ s * x) ^ p = 1 + (p : A) ^ (s + 1) * (x + (p : A) * z) := by
  obtain ⟨z, w⟩ := cubic_remainder ((p : A) ^ s * x) p
  have hp := Fact.out (p := p.Prime)
  have dv : p ^ (s + 2) ∣ (p.choose 2) * p ^ (s + s) := by
    rcases ok with h | h
    · exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (by omega)) _
    · obtain ⟨u, hu⟩ := hp.dvd_choose_self (by decide : 2 ≠ 0) h
      rw [hu]; use u * p ^ (s - 1)
      calc
        p * u * p ^ (s + s) = u * p ^ (s + s + 1) := by ring
        _ = u * p ^ ((s + 2) + (s - 1)) := by congr 2; omega
        _ = _ := by rw [pow_add]; ring
  obtain ⟨v, hv⟩ := dv
  have h3 : s + s + s = s + 2 + (s + s - 2) := by omega
  refine ⟨(v : A) * x ^ 2 + (p : A) ^ (s + s - 2) * z * x ^ 3, ?_⟩
  rw [w];
  have C : (p.choose 2 : A) * (p : A) ^ (s + s) = (p : A) ^ (s + 2) * v := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using congrArg (Nat.cast : ℕ → A) hv
  have C3 :
    (p : A) ^ s * (p : A) ^ s * (p : A) ^ s = (p : A) ^ (s + 2) * (p : A) ^ (s + s - 2) := by
    simp only [← pow_add, h3]
  rw [pow_add] at C; rw [show (p : A) ^ (s + 2) = (p : A) ^ s * p ^ 2 by ring] at C C3
  rw [pow_succ]; linear_combination x ^ 2 * C + x ^ 3 * z * C3

private theorem repeated {A : Type*} [CommRing A] (p s : ℕ) [Fact p.Prime] (hs : 0 < s)
    (ok : 2 ≤ s ∨ 2 < p) (x : A) (b : ℕ) :
    ∃ z : A, (1 + (p : A) ^ s * x) ^ (p ^ b) = 1 + (p : A) ^ (s + b) * (x + p * z) := by
  induction b with
  | zero => exact ⟨0, by simp⟩
  | succ b ih =>
    obtain ⟨z, h⟩ := ih
    obtain ⟨w, hh⟩ := step p (s + b) (by omega) (by omega) (x + p * z)
    use z + w; rw [pow_succ, pow_mul, h, hh]; ring

private theorem scaling {A : Type*} [CommRing A] (p s : ℕ) (hs : 0 < s) (x : A) (c : ℕ) :
    ∃ z : A, (1 + (p : A) ^ s * x) ^ c = 1 + (p : A) ^ s * (c * x + p * z) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  induction c with
  | zero => exact ⟨0, by simp⟩
  | succ c ih =>
    obtain ⟨z, h⟩ := ih; use z + (p : A) ^ r * x * (c * x + p * z)
    rw [pow_succ _ c, h, Nat.cast_succ, pow_succ]; ring

private def reduceP (p : ℕ) :=
  PowerSeries.map (Int.castRingHom (ZMod p))

private theorem cp (W : P) (p n : ℕ) : coeff n (reduceP p W) = ((coeff n W : ℤ) : ZMod p) :=
  coeff_map ..

private theorem redp (p : ℕ) : reduceP p (p : P) = 0 := by
  change (PowerSeries.map _) _ = _;
  rw [map_natCast];
  rw [← map_natCast (PowerSeries.C (R := ZMod p)), ZMod.natCast_self, map_zero]

private theorem dyad (n : ℕ) : coeff n (reduceP 2 (B 2 + (B 2) ^ 2)) = -(n : ZMod 2)⁻¹ := by
  have one (m : ℕ) : coeff m (reduceP 2 (B 2)) = if m = 0 then 0 else 1 := by
    rw [cp]; simp only [B, coeff_mk]; by_cases h : m = 0
    · simp [table, h]
    · by_cases e : 2 ∣ m
      · simp [table, h, Nat.mod_eq_zero_of_dvd e]
      · rw [tab_res _ _ e, ite_eq_right h]
        have w := (ZMod.natCast_eq_zero_iff m 2).not.mpr e
        have u : (m : ZMod 2) = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ w
        rw [u]; decide +kernel
  have exp : (reduceP 2 (B 2)) ^ 2 = expand 2 (by decide) (reduceP 2 (B 2)) := by
    simpa only [ZMod.card] using (FiniteField.PowerSeries.expand_card (reduceP 2 (B 2))).symm
  rw [map_add, map_pow, map_add, exp, coeff_expand, one, one]
  by_cases h : n = 0
  · simp [h]
  · by_cases e : 2 ∣ n
    · have pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h) e) (by decide : 0 < 2)
      simp only [h, e, pos.ne', (ZMod.natCast_eq_zero_iff n 2).mpr e, ite_true, ite_false,
        inv_zero, neg_zero]
      decide +kernel
    · have u : (n : ZMod 2) = 1 :=
        (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ ((ZMod.natCast_eq_zero_iff n 2).not.mpr e)
      simp [h, e, u]

private theorem raised (p a : ℕ) [Fact p.Prime] (ha : 0 < a) :
    let v := (24 : ℕ).factorization p
    let c := 24 / p ^ v
    ∃ W : P,
      (ratio p : P) ^ (24 * p ^ (a - 1)) = 1 + (p : P) ^ (a + v) * W ∧
        ∀ n, coeff n (reduceP p W) = -(c : ZMod p) * (n : ZMod p)⁻¹ := by
  intro v c
  let hp := Fact.out (p := p.Prime)
  have work (s k t : ℕ) (hs : 0 < s) (ok : 2 ≤ s ∨ 2 < p) (Y : P)
    (hy : (ratio p : P) ^ t = 1 + (p : P) ^ s * Y)
    (hsig : ∀ n, coeff n (reduceP p Y) = -(n : ZMod p)⁻¹)
    (ex : t * p ^ k * c = 24 * p ^ (a - 1)) (ec : s + k = a + v) :
    ∃ W : P,
      (ratio p : P) ^ (24 * p ^ (a - 1)) = 1 + (p : P) ^ (a + v) * W ∧
        ∀ n, coeff n (reduceP p W) = -(c : ZMod p) * (n : ZMod p)⁻¹ := by
    obtain ⟨z, hz⟩ := repeated p s hs ok Y k
    obtain ⟨w, hw⟩ := scaling p (s + k) (by omega) (Y + p * z) c
    use (c : P) * (Y + p * z) + p * w; constructor
    · rw [← ex, pow_mul, pow_mul, hy, hz, hw, ec]
    · intro n
      have p0 : (p : PowerSeries (ZMod p)) = 0 :=
        (map_natCast (reduceP p) p).symm.trans (redp p)
      simp only [map_add, map_mul, map_natCast, p0, zero_mul, add_zero]
      rw [← map_natCast (PowerSeries.C (R := ZMod p)) c, coeff_C_mul, hsig]; ring
  by_cases e : p = 2
  · subst p; have V : v = 3 := by decide +kernel
    have C : c = 3 := by decide +kernel
    apply work 2 (a + 1) 2 (by decide) (Or.inl le_rfl) (B 2 + (B 2) ^ 2) _ dyad
    · rw [C, show a + 1 = (a - 1) + 2 by omega, pow_add]; ring
    · omega
    · rw [local_ratio]; norm_num; ring
  · have hpc : p ^ v * c = 24 := Nat.mul_div_cancel' (Nat.ordProj_dvd 24 p)
    apply work 1 ((a - 1) + v) 1 (by decide) (Or.inr (by have := hp.two_le; omega)) (B p) _ _
    · rw [one_mul, pow_add, mul_assoc, hpc, mul_comm]
    · omega
    · simpa using local_ratio p
    · intro n; rw [cp]; simp only [B, coeff_mk]; by_cases h : p ∣ n
      · have z := (ZMod.natCast_eq_zero_iff n p).mpr h
        simp [table, z, Nat.mod_eq_zero_of_dvd h, e]
      · exact tab_res _ _ h

private noncomputable def dil (j : ℕ) : P →+* P :=
  if h : j = 0 then RingHom.id _ else (expand j h).toRingHom

private theorem gather (p s : ℕ) (hs : 0 < s) (S : Finset ℕ) (L : ℕ → P) :
    ∃ W : P,
      (∏ i ∈ S, (1 + (p : P) ^ s * L i)) = 1 + (p : P) ^ s * W ∧
        reduceP p W = ∑ i ∈ S, reduceP p (L i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j S hj ih =>
    obtain ⟨W, h, e⟩ := ih
    use L j + W + (p : P) ^ s * L j * W; rw [prod_insert hj, sum_insert hj, h]
    exact
      ⟨by ring, by
        simp only [map_add, map_mul, map_pow, redp, zero_pow hs.ne', zero_mul, add_zero, e]⟩

private theorem coeff_total (p N n : ℕ) [Fact p.Prime] (hn : 0 < n) (hN : n ≤ N) (c : ℕ)
    (V : P) (hsig : ∀ k, coeff k (reduceP p V) = -(c : ZMod p) * (k : ZMod p)⁻¹) :
    coeff n (∑ i ∈ Icc 1 N, reduceP p (dil i V)) =
      -(c : ZMod p) * ∑ d ∈ n.divisors.filter (fun d ↦ ¬p ∣ d), (d : ZMod p)⁻¹ := by
  classical
  rw [map_sum]
  have each (i : ℕ) (hi : i ∈ Icc 1 N) :
    coeff n (reduceP p (dil i V)) =
      if i ∣ n then -(c : ZMod p) * ((n / i : ℕ) : ZMod p)⁻¹ else 0 := by
    have ip : 0 < i := (mem_Icc.mp hi).1
    unfold dil reduceP; rw [dite_eq_right ip.ne'];
    change coeff n ((expand i ip.ne' V).map _) = _
    rw [map_expand, coeff_expand];
    change (if i ∣ n then coeff (n / i) (reduceP p V) else _) = _
    rw [hsig]
  rw [sum_congr rfl each, ← sum_filter]
  have subset : (Icc 1 N).filter (· ∣ n) = n.divisors := by
    ext d; simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact
      ⟨fun h ↦ ⟨h.2, hn.ne'⟩, fun h ↦
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn, (Nat.le_of_dvd hn h.1).trans hN⟩, h.1⟩⟩
  rw [subset, ← mul_sum, Nat.sum_div_divisors n (fun d : ℕ ↦ (d : ZMod p)⁻¹)]; congr 1
  symm; apply sum_subset (filter_subset _ _); intro i hi h
  have d : p ∣ i := by simpa [hi] using h
  rw [(ZMod.natCast_eq_zero_iff i p).mpr d, inv_zero]

/-- **The first congruence layer of discriminant Frobenius quotients**

Take the normalized discriminant product through any positive degree bound and compare its
prime-power power with the product at the prime-th power of the variable. After division by the
latter to the preceding prime power, subtract one. Every resulting coefficient is divisible by
the prime to the exponent a plus its valuation in 24. After this division the coefficient in
degree n is minus the prime-free part of 24 times the sum of the inverses of the divisors of n
prime to the chosen prime, computed in the residue field. This holds through the degree bound;
the first coefficient already attains the exact exponent. The denominator has constant term one.

Source: Paul Garrett, [The product expansion of the modular discriminant](https://www-users.cse.umn.edu/~garrett/m/mfms/notes_c/formule_classique.pdf#page=1),
§1, pp. 1–2, for the reciprocal-divisor series and the product with exponent 24. The exact first
layer, including the cases of two and three, is derived here. -/
public theorem first_congruence_layer_of_discriminant_frobenius_quotients (p a N : ℕ)
    [Fact p.Prime] (ha : 0 < a) (hN : 0 < N) :
    let D (y : PowerSeries ℤ) := ∏ i ∈ Icc 1 N, (1 - y ^ i) ^ 24
    let v := (24 : ℕ).factorization p
    let c := 24 / p ^ v
    IsUnit (D (PowerSeries.X ^ p)) ∧
      ∃ W : PowerSeries ℤ,
        (D PowerSeries.X) ^ (p ^ a) =
            (1 + (p : PowerSeries ℤ) ^ (a + v) * W) *
              (D (PowerSeries.X ^ p)) ^ (p ^ (a - 1)) ∧
          (∀ n,
              0 < n →
                n ≤ N →
                  ((PowerSeries.coeff n W : ℤ) : ZMod p) =
                    -(c : ZMod p) *
                      ∑ d ∈ n.divisors.filter (fun d ↦ ¬p ∣ d), (d : ZMod p)⁻¹) ∧
            ¬(p : ℤ) ∣ PowerSeries.coeff 1 W := by
  intro D v c
  have hp := Fact.out (p := p.Prime)
  have non (i : ℕ) (h : i ∈ Icc 1 N) : i ≠ 0 := Nat.ne_of_gt (mem_Icc.mp h).1
  constructor
  · apply isUnit_iff_constantCoeff.mpr
    simp only [D, map_prod, map_pow, map_sub, map_one, constantCoeff_X, zero_pow hp.ne_zero]
    convert isUnit_one (M := ℤ) using 1
    exact prod_eq_one fun i hi ↦ by simp [non _ hi]
  obtain ⟨V, hv, hsig⟩ := raised p a ha
  let t := 24 * p ^ (a - 1)
  have cpow : p * t = 24 * p ^ a :=
    calc
      p * (24 * p ^ (a - 1)) = 24 * p ^ ((a - 1) + 1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel ha]
  change (ratio p : P) ^ t = 1 + (p : P) ^ (a + v) * V at hv
  have Uw :
    firstUnit 1 one_ne_zero ^ (24 * p ^ a) = ratio p ^ t * firstUnit p hp.ne_zero ^ t := by
    rw [← mul_pow, ratio, div_mul_cancel, ← pow_mul, cpow]
  have base : (1 - X : P) ^ (24 * p ^ a) = (1 + (p : P) ^ (a + v) * V) * (1 - X ^ p) ^ t := by
    have E := congrArg (fun z : Pˣ ↦ (z : P)) Uw
    simpa only [Units.val_pow_eq_pow_val, Units.val_mul, valU, pow_one, hv] using E
  have loc (i : ℕ) (hi : i ∈ Icc 1 N) :
    ((1 - X ^ i : P) ^ 24) ^ (p ^ a) =
      (1 + (p : P) ^ (a + v) * dil i V) * ((1 - (X ^ p) ^ i) ^ 24) ^ (p ^ (a - 1)) := by
    have E := congrArg (dil i) base
    have Xd : dil i X = X ^ i := by
      simp only [dil, dite_eq_right (non _ hi)];
      exact expand_X _ _
    simp only [map_pow, map_sub, map_one, Xd, map_mul, map_add, map_natCast] at E
    rw [← pow_mul, ← pow_mul,
      show (X ^ p : P) ^ i = (X ^ i) ^ p by rw [← pow_mul, ← pow_mul, Nat.mul_comm p i]];
    exact E
  obtain ⟨W, e, h⟩ := gather p (a + v) (by omega) (Icc 1 N) (fun i ↦ dil i V)
  have sig (n) (hn : 0 < n) (hnN : n ≤ N) := coeff_total p N n hn hnN c V hsig
  have sig' (n) (hn : 0 < n) (hnN : n ≤ N) : ((coeff n W : ℤ) : ZMod p) = _ :=
    (cp W p n).symm.trans ((congrArg (coeff n) h).trans (sig n hn hnN))
  refine ⟨W, ?_, sig', ?_⟩
  · dsimp only [D]; rw [← prod_pow, prod_congr rfl loc, prod_mul_distrib, e, prod_pow]
  · have H := sig' 1 (by decide) hN
    have z : ¬p ∣ 1 := hp.not_dvd_one
    have f : (Finset.filter (fun d ↦ ¬p ∣ d) (1 : ℕ).divisors) = { 1 } := by
      ext j;
      simp only [mem_filter, Nat.divisors_one, mem_singleton]; aesop
    rw [f, Finset.sum_singleton, Nat.cast_one, inv_one, mul_one] at H
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, H]
    intro hz
    exact
      Nat.not_dvd_ordCompl hp (by decide : 24 ≠ 0)
        ((ZMod.natCast_eq_zero_iff c p).mp (neg_eq_zero.mp hz))

end MetaMathlibExt
