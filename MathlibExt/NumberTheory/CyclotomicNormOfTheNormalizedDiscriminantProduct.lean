/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib

/-! # The product over all rotations of a normalized discriminant -/

namespace MetaMathlibExt

open Finset Polynomial

private theorem oneorbit {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {A : Type*}
    [CommRing A] [Algebra ℂ A] (y : A) :
    ∏ j ∈ range m, (1 - algebraMap ℂ A (ζ ^ j) * y) = 1 - y ^ m := by
  classical
  let nz : NeZero m := ⟨hm.ne'⟩
  have eq : Polynomial.nthRootsFinset m (1 : ℂ) = (range m).image (ζ ^ ·) := by
    ext u; simp only [Polynomial.mem_nthRootsFinset hm, mem_image, mem_range]
    constructor
    · exact hζ.eq_pow_of_pow_eq_one
    · rintro ⟨j, _, rfl⟩; rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have poly : (∏ j ∈ range m, (1 - C (ζ ^ j) * X : ℂ[X])) = 1 - X ^ m := by
    apply Polynomial.funext; intro t
    simp only [eval_prod, eval_sub, eval_mul, eval_one, eval_C, eval_X, eval_pow]
    have q := hζ.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) t hm
    rwa [one_pow, eq, prod_image hζ.injOn_pow, eq_comm] at q
  simpa using congrArg (Polynomial.aeval y) poly

private theorem blocks {T : Type*} [CommMonoid T] (f : ℕ → T) (k : ℕ)
    (h : ∀ j, f (j + k) = f j) (g : ℕ) :
    ∏ j ∈ range (g * k), f j = (∏ j ∈ range k, f j) ^ g := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Nat.succ_mul, add_comm (g * k), prod_range_add, pow_succ]
    simp_rw [add_comm k, h]; rw [ih, mul_comm]

private theorem rotated {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {A : Type*}
    [CommRing A] [Algebra ℂ A] (x : A) (n : ℕ) :
    ∏ j ∈ range m, (1 - (algebraMap ℂ A (ζ ^ j) * x) ^ n) =
      (1 - x ^ (m * (n / m.gcd n))) ^ (m.gcd n) := by
  let g := m.gcd n; let k := m / g
  have pos : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have h : IsPrimitiveRoot (ζ ^ n) k := hζ.pow_div_gcd n pos.ne'
  have K : k * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have N : n / g * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have P : n * k = m * (n / g) :=
    calc
      n * k = (n / g * g) * k := by rw [N]
      _ = (k * g) * (n / g) := by ring
      _ = _ := by rw [K]
  let f (j : ℕ) := 1 - algebraMap ℂ A ((ζ ^ n) ^ j) * x ^ n
  have per (j) : f (j + k) = f j := by simp only [f, pow_add, h.pow_eq_one, mul_one]
  have W := blocks f k per g
  rw [mul_comm g k, K] at W
  have eq : ∏ j ∈ range k, f j = 1 - x ^ (m * (n / g)) := by
    rw [show (∏ j ∈ range k, f j) = 1 - (x ^ n) ^ k from
        oneorbit (Nat.div_pos (Nat.gcd_le_left _ hm) pos) h _,
      ← pow_mul, P]
  rw [← eq, ← W]; apply prod_congr rfl; intro j _
  simp only [f, mul_pow, ← map_pow, ← pow_mul, mul_comm j n]

private theorem multRange {T : Type*} [CommMonoid T] (d N : ℕ) (hd : 0 < d) (F : ℕ → T)
    (tail : ∀ i ∈ Icc 1 N, N < d * i → F i = 1) :
    (∏ n ∈ Icc 1 N, if d ∣ n then F (n / d) else 1) = ∏ i ∈ Icc 1 N, F i := by
  classical
  rw [← prod_filter]; symm
  let S := (Icc 1 N).filter fun i ↦ d * i ≤ N
  calc
    _ = ∏ i ∈ S, F i :=
      (prod_subset (filter_subset _ _)
          (by intro i hi hn; exact tail i hi (by simpa [S, hi] using hn))).symm
    _ = _ := by
      apply prod_nbij (d * ·)
      · intro i hi; simp only [S, mem_filter, mem_Icc] at hi ⊢
        exact ⟨⟨Nat.mul_pos hd hi.1.1, hi.2⟩, dvd_mul_right _ _⟩
      · intro i _ j _ h; exact Nat.eq_of_mul_eq_mul_left hd h
      · intro n hn; simp only [mem_coe, mem_filter, mem_Icc] at hn
        refine ⟨n / d, ?_, Nat.mul_div_cancel' hn.2⟩
        simp only [S, mem_coe, mem_filter, mem_Icc, Nat.mul_div_cancel' hn.2]
        exact
          ⟨⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hd, (Nat.div_le_self _ _).trans hn.1.2⟩,
            hn.1.2⟩
      · intro i _; rw [Nat.mul_div_cancel_left _ hd]

open ArithmeticFunction

private theorem muSum (n : ℕ) : ∑ d ∈ n.divisors, moebius d = if n = 1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

private theorem sumPower {T : Type*} [CommGroup T] (s : Finset ℕ) (f : ℕ → ℤ) (x : T) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [sum_insert h, prod_insert h, zpow_add, ih]

private theorem sieve {T : Type*} [CommGroup T] (k N : ℕ) (hk : 0 < k) (f : ℕ → T)
    (tail : ∀ i, N < i → f i = 1) :
    (∏ i ∈ Icc 1 N, if k.Coprime i then f i else 1) =
      ∏ d ∈ k.divisors, (∏ i ∈ Icc 1 N, f (d * i)) ^ (moebius d) := by
  classical
  have W (i : ℕ) :
    (if k.Coprime i then f i else 1) =
      ∏ d ∈ k.divisors, (if d ∣ i then (f i) ^ (moebius d) else 1) := by
    rw [← prod_filter]
    have E : k.divisors.filter (· ∣ i) = (k.gcd i).divisors := by
      ext d;
      simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hk.ne', Nat.gcd_ne_zero_left hk.ne']
    rw [E, ← sumPower, muSum]; change (if k.gcd i = 1 then _ else _) = _
    split_ifs <;> simp
  simp_rw [W]; rw [prod_comm]; apply prod_congr rfl; intro d hd
  have hp := Nat.pos_of_mem_divisors hd
  rw [← Finset.prod_zpow]
  calc
    _ = (∏ i ∈ Icc 1 N, if d ∣ i then (f (d * (i / d))) ^ (moebius d) else 1) := by
      apply prod_congr rfl; intro i _; split_ifs with hi
      · rw [Nat.mul_div_cancel' hi]
      · rfl
    _ = _ := multRange d N hp (fun i ↦ f (d * i) ^ moebius d) (fun i _ h ↦ by simp [tail _ h])

private theorem divisor_filter {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) :
    m.divisors.filter (fun g ↦ g * d ∣ m) = (m / d).divisors := by
  ext g;
  rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors, Nat.dvd_div_iff_mul_dvd hd, mul_comm d]
  have pos := Nat.div_pos (Nat.le_of_dvd hm hd) (Nat.pos_of_dvd_of_pos hd hm)
  exact ⟨fun h ↦ ⟨h.2, pos.ne'⟩, fun h ↦ ⟨⟨dvd_trans (dvd_mul_right _ _) h.1, hm.ne'⟩, h.1⟩⟩

private theorem collect {T : Type*} [CommGroup T] (m N : ℕ) (hm : 0 < m) (U : ℕ → T)
    (ht : ∀ j, N < j → U j = 1) :
    (∏ n ∈ Icc 1 N, U (m * (n / m.gcd n)) ^ m.gcd n) =
      ∏ d ∈ m.divisors,
        (∏ i ∈ Icc 1 N, U (m * d * i)) ^
          (moebius d * ((∑ g ∈ (m / d).divisors, g : ℕ) : ℤ)) := by
  classical
  let E (d : ℕ) := ∏ i ∈ Icc 1 N, U (m * d * i)
  have block (g : ℕ) (hg : g ∈ m.divisors) :
    (∏ n ∈ (Icc 1 N).filter (fun n ↦ m.gcd n = g), U (m * (n / m.gcd n)) ^ (m.gcd n)) =
      ∏ d ∈ (m / g).divisors, (E d) ^ (moebius d * (g : ℤ)) := by
    have gd := (Nat.mem_divisors.mp hg).1; have gp := Nat.pos_of_mem_divisors hg
    have gl := Nat.le_of_dvd hm gd
    have cond (n) (hd : g ∣ n) : m.gcd n = g ↔ (m / g).Coprime (n / g) := by
      have e : m.gcd n = g * ((m / g).gcd (n / g)) := by
        rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' gd, Nat.mul_div_cancel' hd]
      rw [e, Nat.coprime_iff_gcd_eq_one]; constructor
      · intro e; exact Nat.eq_of_mul_eq_mul_left gp (e.trans (Nat.mul_one _).symm)
      · intro e; rw [e, mul_one]
    let f (i : ℕ) := U (m * i) ^ g
    have a :
      (∏ n ∈ (Icc 1 N).filter (fun n ↦ m.gcd n = g), U (m * (n / m.gcd n)) ^ (m.gcd n)) =
        ∏ i ∈ Icc 1 N, if (m / g).Coprime i then f i else 1 := by
      rw [prod_filter, ←
        multRange g N gp (fun i ↦ if (m / g).Coprime i then f i else 1)
          (by
            intro i hi h; have hh : N < m * i := h.trans_le (Nat.mul_le_mul_right i gl);
            simp [f, ht _ hh])]
      apply prod_congr rfl; intro n _; by_cases e : m.gcd n = g
      · have hd : g ∣ n := e ▸ Nat.gcd_dvd_right m n
        simp [e, hd, (cond n hd).mp e, f]
      · by_cases hd : g ∣ n
        · simp [e, hd, mt (cond n hd).mpr e]
        · simp [e, hd]
    rw [a,
      sieve (m / g) N (Nat.div_pos gl gp) f
        (fun j hj ↦ by simp [f, ht _ (hj.trans_le (Nat.le_mul_of_pos_left j hm))])]
    apply prod_congr rfl; intro d _
    simp only [f, ← mul_assoc, E, ← zpow_natCast, prod_zpow, ← zpow_mul, mul_comm (g : ℤ)]
  rw [←
    prod_fiberwise_of_maps_to (t := m.divisors) (g := fun n ↦ m.gcd n)
      (fun n _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hm.ne'⟩)]
  simp_rw [prod_congr rfl block]
  have expand (g : ℕ) (hg : g ∈ m.divisors) :
    (∏ d ∈ (m / g).divisors, E d ^ (moebius d * (g : ℤ))) =
      ∏ d ∈ m.divisors, if d * g ∣ m then E d ^ (moebius d * (g : ℤ)) else 1 :=
    by rw [← prod_filter, divisor_filter hm (Nat.dvd_of_mem_divisors hg)]
  rw [prod_congr rfl expand, prod_comm]; apply prod_congr rfl; intro d hd
  simp_rw [mul_comm d];
  rw [← prod_filter, divisor_filter hm (Nat.dvd_of_mem_divisors hd), ← sumPower]
  simp [Finset.mul_sum, E]

/-- **The norm of the normalized discriminant product under rotations**

Multiply the normalized discriminant product over all rotations of its variable by powers of a
primitive root of unity of order m. In any truncation the result is a product of integral series
in the m-th power of the variable. Each divisor d of m gives the normalized product at power md,
raised to the Möbius value of d times the sum of the divisors of m/d. The factors are units,
so this formula includes its negative exponents. No squarefreeness assumption on m is needed.
The identity is expressed at any element whose power past the chosen truncation is zero.

Source: Paul Garrett, [The product expansion of the modular discriminant](https://www-users.cse.umn.edu/~garrett/m/mfms/notes_c/formule_classique.pdf#page=1),
§1, pp. 1–2, for the product with exponent 24 after the initial variable is removed. The formula
for the product of all rotations is derived here. -/
public theorem cyclotomic_norm_of_the_normalized_discriminant_product {A : Type*} [CommRing A]
    [Algebra ℂ A] (N m : ℕ) (hm : 0 < m) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m) (x : A)
    (hx : x ^ (N + 1) = 0) :
    let D (y : A) := ∏ i ∈ Icc 1 N, (1 - y ^ i) ^ 24
    ∃ U : ℕ → Aˣ,
      (∀ d, 0 < d → (U d : A) = D (x ^ d)) ∧
        (∏ j ∈ range m, D (algebraMap ℂ A (ζ ^ j) * x)) =
          ((∏ d ∈ m.divisors,
              (U (m * d)) ^
                (ArithmeticFunction.moebius d * ((∑ g ∈ (m / d).divisors, g : ℕ) : ℤ))) :
            Aˣ) :=
  by
  intro D;
  classical
  let nil : IsNilpotent x := ⟨N + 1, hx⟩
  let V (k : ℕ) : Aˣ := if h : k = 0 then 1 else (nil.pow_of_pos h).isUnit_one_sub.unit ^ 24
  have Vv (k) (hk : 0 < k) : (V k : A) = (1 - x ^ k) ^ 24 := by simp [V, hk.ne']
  have tail (j : ℕ) (hj : N < j) : V j = 1 := by
    apply Units.ext;
    rw [Vv _ (by omega), pow_eq_zero_of_le hj hx]; simp
  let U (e : ℕ) := ∏ i ∈ Icc 1 N, V (e * i)
  refine ⟨U, ?_, ?_⟩
  · intro e he; dsimp only [D, U]; rw [← Units.coeHom_apply, map_prod]; apply prod_congr rfl;
    intro i hi
    change (V (e * i) : A) = _
    rw [Vv _ (Nat.mul_pos he (mem_Icc.mp hi).1), pow_mul]
  · have H := congrArg (fun u : Aˣ ↦ (u : A)) (collect m N hm V tail)
    change Units.coeHom A _ = _ at H
    rw [map_prod] at H
    dsimp only [D]; rw [prod_comm]; refine Eq.trans ?_ H
    apply prod_congr rfl; intro i hi
    have pos := (mem_Icc.mp hi).1
    have kpos : 0 < i / m.gcd i :=
      Nat.div_pos (Nat.gcd_le_right _ pos) (Nat.gcd_pos_of_pos_left _ hm)
    rw [prod_pow, rotated hm hζ, map_pow, Units.coeHom_apply, Vv _ (Nat.mul_pos hm kpos), ←
      pow_mul, ← pow_mul, mul_comm _ 24]

end MetaMathlibExt
