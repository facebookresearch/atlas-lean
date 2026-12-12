/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.SylvesterSequence
import MathlibExt.Algebra.QuadraticAlgebra.SmallDiscriminant
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perfect powers in Sylvester’s sequence

For a hypothetical prime power, the congruences modulo 4 and 9 exclude exponents 2 and 3.
For larger primes the Eisenstein integer of norm `Sₙ` and its conjugate are coprime.
Their product is a power, so its first factor is itself a power up to a unit. The imaginary
coefficient of that power cannot be one: a 2-adic lifting argument handles `p ≡ 1 (mod 6)`,
and reduction modulo `p` handles `p ≡ 5 (mod 6)`.

## Reference

* A. Makki Naciri, *A Note on Sylvester’s Sequence*, INTEGERS 24 (2024), A117,
  Proposition 3(a), pp. 5–6. <https://math.colgate.edu/~integers/y117/y117.pdf>

The reference uses a general Lebesgue–Nagell classification. Here only the residue classes
occurring in the recurrence are treated, without appealing to either general classification.
-/

namespace MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted.PowerObstruction

private abbrev E := QuadraticAlgebra ℤ (-1) (-1)
private lemma im_mul_int (a : ℤ) (d : E) : ((a : E) * d).im = a * d.im := by
  simp [QuadraticAlgebra.im_mul]

private lemma first_order {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    ∃ w : R, (1 + x) ^ n = 1 + (n : R) * x + x ^ 2 * w := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨w + n + x * w, by rw [pow_succ, hw, Nat.cast_succ]; ring⟩

private lemma lift_two (b u d : E) (hu : u = 1 + 4 * d) (hd : Odd (b * d).im) (s : ℕ) :
    ∃ D : E, u ^ (2 ^ s) = 1 + ((2 ^ (s + 2) : ℤ) : E) * D ∧ Odd (b * D).im := by
  induction s with
  | zero => exact ⟨d, by norm_num at * ; assumption, hd⟩
  | succ s ih =>
    obtain ⟨D, hD, hodd⟩ := ih
    let H : ℤ := 2 ^ (s + 1)
    have hh : (2 ^ (s + 2) : ℤ) = 2 * H := by dsimp [H]; ring
    have hnext : (2 ^ (s + 1 + 2) : ℤ) = 4 * H := by dsimp [H]; ring
    refine ⟨D + (H : E) * D ^ 2, ?_, ?_⟩
    · rw [pow_succ (2 : ℕ) s, pow_mul, hD, hh, hnext]; push_cast; ring
    · obtain ⟨q, hq⟩ := hodd
      use q + 2 ^ s * (b * D ^ 2).im
      rw [mul_add, show b * ((H : E) * D ^ 2) =
          (H : E) * (b * D ^ 2) by ring, QuadraticAlgebra.im_add, im_mul_int, hq]
      dsimp [H]; ring

private lemma no_return (b u d : E) (hu : u = 1 + 4 * d) (hd : Odd (b * d).im) (k : ℕ)
    (hk : k ≠ 0) :
    (b * u ^ k).im ≠ b.im := by
  obtain ⟨s, m, hm, hk'⟩ := Nat.exists_eq_two_pow_mul_odd hk
  obtain ⟨D, hD, oddD⟩ := lift_two b u d hu hd s
  let H : ℤ := 2 ^ (s + 2)
  have hD' : u ^ (2 ^ s) = 1 + (H : E) * D := hD
  obtain ⟨w, hw⟩ := first_order ((H : E) * D) m
  rw [hk', pow_mul, hD', hw]
  have hf : b * (1 + (m : E) * ((H : E) * D) + ((H : E) * D) ^ 2 * w) = b +
      (H : E) * (((m : ℤ) : E) * (b * D) + (H : E) * (b * D ^ 2 * w)) := by
    push_cast; ring
  rw [hf, QuadraticAlgebra.im_add, im_mul_int, QuadraticAlgebra.im_add, im_mul_int, im_mul_int]
  intro h
  have hzero : H * ((m : ℤ) * (b * D).im + H * (b * D ^ 2 * w).im) = 0 := by omega
  have hH : H ≠ 0 := by dsimp [H]; positivity
  have he := (mul_eq_zero.mp hzero).resolve_left hH
  obtain ⟨v, hv⟩ := oddD
  obtain ⟨r, hr⟩ := hm
  have h2 : H = 2 * 2 ^ (s + 1) := by dsimp [H]; ring
  rw [hv, h2, hr] at he; push_cast at he; ring_nf at he; omega

private def omegaE : E := ⟨0, 1⟩
private lemma omegaE_cube : omegaE ^ 3 = 1 := by decide

private lemma base_six (l : ℤ) (b : E) (hb : b = ⟨4 * l + 2, 1⟩) :
    ∃ d : E, b ^ 6 = 1 + 4 * d ∧ Odd (b * d).im := by
  let a := 2 * l + 1
  let d : E := ⟨a * (-3 + 40 * a ^ 2 - 60 * a ^ 3 + 16 * a ^ 5),
      a * (-3 + 15 * a - 60 * a ^ 3 + 48 * a ^ 4)⟩
  refine ⟨d, ?_, ?_⟩
  · subst b; ext <;> norm_num [pow_succ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, d, a,
      show (4 : E).re = 4 by decide, show (4 : E).im = 0 by decide,
      show (1 : E).re = 1 by decide, show (1 : E).im = 0 by decide] <;> ring
  · subst b
    let v := -11 + 35 * a - 84 * a ^ 3 + 56 * a ^ 4
    -- im(b*d) = a² (2v+1), and a is odd.
    have hv : ((⟨4 * l + 2, 1⟩ : E) * d).im = a ^ 2 * (2 * v + 1) := by
      dsimp [d, a, v]; ring
    rw [hv]; exact ((show Odd a from ⟨l, rfl⟩).pow).mul ⟨v, rfl⟩

private lemma im_six_five (l : ℤ) (k : ℕ) (b : E) (hb : b = ⟨4 * l + 2, 1⟩) :
    (b ^ (6 * k + 5)).im % 4 = 1 := by
  obtain ⟨d, hd, -⟩ := base_six l b hb
  obtain ⟨w, hw⟩ := first_order (4 * d) k
  have he : b ^ (6 * k + 5) = b ^ 5 + ((4 : ℤ) : E) * (b ^ 5 * ((k : E) * d + 4 * d ^ 2 * w)) := by
    rw [pow_add, pow_mul, hd, hw]; norm_num; ring
  rw [he, QuadraticAlgebra.im_add, im_mul_int]; subst b
  simp [pow_succ, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul]; ring_nf; omega

private lemma im_six_one (l : ℤ) (k : ℕ) (b : E) (hb : b = ⟨4 * l + 2, 1⟩) :
    (b ^ (6 * k + 1)).im % 4 = 1 := by
  obtain ⟨d, hd, -⟩ := base_six l b hb
  obtain ⟨w, hw⟩ := first_order (4 * d) k
  have he : b ^ (6 * k + 1) = b + ((4 : ℤ) : E) * (b * ((k : E) * d + 4 * d ^ 2 * w)) := by
    rw [pow_succ, pow_mul, hd, hw]; norm_num; ring
  rw [he, QuadraticAlgebra.im_add, im_mul_int, hb]; change (1 + 4 * _) % 4 = 1; omega

private lemma im_prime (l : ℤ) (p : ℕ) (hp : p.Prime) (b : E) (hb : b = ⟨4 * l + 2, 1⟩) :
    (p : ℤ) ∣ (b ^ p).im - (omegaE ^ p).im := by
  have h' : b = ((4 * l + 2 : ℤ) : E) + omegaE := by
    subst b
    ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, omegaE, add_zero, zero_add,
            Int.cast_id]
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (((4 * l + 2 : ℤ) : E)) omegaE
  rw [h', hu]; refine ⟨((((4 * l + 2 : ℤ) : E)) * omegaE * u).im, ?_⟩
  rw [show (p : E) * ((4 * l + 2 : ℤ) : E) * omegaE * u = (((p : ℤ) : E)) * (((4 * l + 2 : ℤ) :
      E) * omegaE * u) by push_cast; ring]
  simp only [QuadraticAlgebra.im_add, im_mul_int, ← Int.cast_pow, QuadraticAlgebra.im_intCast]; ring

/-- The Eisenstein coefficient obstruction for prime exponents at least five. -/
private theorem prime_im_ne_unit (l : ℤ) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    let b : E := ⟨4 * l + 2, 1⟩; (b ^ p).im ≠ 1 ∧ (b ^ p).im ≠ -1 := by
  let b : E := ⟨4 * l + 2, 1⟩
  change (b ^ p).im ≠ 1 ∧ (b ^ p).im ≠ -1
  have h2 : ¬ 2 ∣ p := by intro h; rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have h3 : ¬ 3 ∣ p := by intro h; rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  let k := p / 6
  have hr : p = 6 * k + 1 ∨ p = 6 * k + 5 := by dsimp [k]; omega
  rcases hr with hr | hr
  · obtain ⟨d, hd, ho⟩ := base_six l b rfl
    have hk : k ≠ 0 := by omega
    have hn := no_return b (b ^ 6) d hd ho k hk
    have hmod := im_six_one l k b rfl
    rw [hr]; constructor
    · rw [pow_succ, pow_mul, mul_comm]; exact hn
    · omega
  · have hmod := im_six_five l k b rfl
    have hd := im_prime l p hp b rfl
    have hω : omegaE ^ p = omegaE ^ 2 := by
      rw [show p = 3 * (2 * k + 1) + 2 by omega, pow_add, pow_mul, omegaE_cube]; simp
    rw [hω, show (omegaE ^ 2).im = -1 by decide] at hd
    rw [← hr] at hmod
    constructor
    · intro h; rw [h] at hd; norm_num at hd
      have hh := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hd
      omega
    · omega

end MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted.PowerObstruction

namespace MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted.PowerObstruction
open QuadraticAlgebra

private lemma six_unit (u : Eˣ) : (u : E) ^ 6 = 1 := by
  have hu := isUnit_iff_norm_isUnit.mp u.isUnit
  generalize (u : E) = z at hu ⊢
  obtain ⟨x, y⟩ := z
  rw [Int.isUnit_iff] at hu
  simp only [Int.reduceNeg, norm_def, neg_mul, one_mul, sub_neg_eq_add] at hu
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    rcases hu with h | h <;> constructor <;> nlinarith [sq_nonneg (2 * y - x), sq_nonneg x]
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    rcases hu with h | h <;> constructor <;> nlinarith [sq_nonneg (2 * x - y), sq_nonneg y]
  obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hy
  interval_cases x <;> interval_cases y <;> norm_num at hu <;> decide

private lemma factors (x y : ℤ) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hmod : (x ^ 2 - x + 1) % 3 = 1) (hpow : x ^ 2 - x + 1 = y ^ p) :
    ∃ g : E, g ^ p = ⟨x, 1⟩ := by
  let : EuclideanDomain E :=
    QuadraticAlgebra.SmallDiscriminant.euclideanDomain (by decide) (by decide)
  let : GCDMonoid E := EuclideanDomain.gcdMonoid E
  let z : E := ⟨x, 1⟩
  have hz : z.norm = x ^ 2 - x + 1 := by simp [z, norm_def]; ring
  have hdel : (z - star z).norm = 3 := by simp [z, norm_def]
  have hc : IsCoprime z.norm (z - star z).norm := by
    rw [hz, hdel]; use 1, -((x ^ 2 - x + 1) / 3); omega
  have hg : IsUnit (gcd z (star z)) := by
    apply isUnit_iff_norm_isUnit.mpr
    apply hc.isRelPrime
    · exact map_dvd QuadraticAlgebra.norm (gcd_dvd_left _ _)
    · exact map_dvd QuadraticAlgebra.norm (dvd_sub (gcd_dvd_left _ _) (gcd_dvd_right _ _))
  have hprod : z * (star z) = (y : E) ^ p := by
    rw [← algebraMap_norm_eq_mul_star, hz, hpow]; push_cast; rfl
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow hg hprod
  have h2 : ¬ 2 ∣ p := by intro h; rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have h3 : ¬ 3 ∣ p := by intro h; rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  let k := p / 6
  have hr : p = 6 * k + 1 ∨ p = 6 * k + 5 := by dsimp [k]; omega
  have h6 := six_unit u
  rcases hr with h | h
  · refine ⟨d * u, ?_⟩
    rw [mul_pow, show (↑u : E) ^ p = (u : E) by rw [h, pow_add, pow_mul, h6]; simp]; exact hu
  · refine ⟨d * (u : E) ^ 5, ?_⟩
    rw [mul_pow, ← pow_mul, show 5 * p = 6 * (5 * k + 4) + 1 by omega, pow_add, pow_mul, h6]
    simpa using hu

private lemma im_dvd_im_pow (g : E) (k : ℕ) : g.im ∣ (g ^ k).im := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, im_mul]
    exact dvd_add (dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)) (dvd_mul_left _ _)

private lemma norm_pos0 (g : E) : 0 ≤ g.norm := by
  simp [norm_def]; nlinarith [sq_nonneg (g.re - g.im), sq_nonneg g.re, sq_nonneg g.im]

/-- Exclusion for prime exponents ≥5 on the Sylvester residue classes. -/
private theorem no_big_prime (x y : ℤ) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hy : 2 ≤ y)
    (h3 : (x ^ 2 - x + 1) % 3 = 1) (h4 : (x ^ 2 - x + 1) % 4 = 3) : x ^ 2 - x + 1 ≠ y ^ p := by
  intro he
  obtain ⟨g, hg⟩ := factors x y p hp hp5 h3 he
  obtain ⟨a, b⟩ := g
  have hb := im_dvd_im_pow (⟨a, b⟩ : E) p
  rw [hg] at hb
  change b ∣ 1 at hb
  have hb' : b = 1 ∨ b = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hb)
  have hn := congrArg (fun z : E => z.norm) hg
  rw [map_pow] at hn
  have hn' : (⟨a, b⟩ : E).norm = y := by
    apply (pow_left_inj₀ (norm_pos0 _) (by omega : 0 ≤ y) (by omega : p ≠ 0)).mp
    rw [hn, ← he, norm_def]; simp; ring
  have h2 : ¬ 2 ∣ p := by intro h; rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hbase : y % 4 = 3 := by
    rw [he] at h4
    by_contra hne
    by_cases hev : Even y
    · have evp : 2 ∣ y ^ p := dvd_pow ((even_iff_two_dvd.mp hev) : 2 ∣ y) (by omega)
      omega
    · have hmod : y ≡ 1 [ZMOD 4] := by change y % 4 = 1; rw [Int.even_iff] at hev; omega
      have he1 := hmod.pow p; simp only [one_pow] at he1
      change y ^ p % 4 = 1 at he1; omega
  -- Up to sign and negative conjugation an Eisenstein root has coordinates (4l+2,1).
  have main (t : ℤ) (hu : (⟨t, 1⟩ : E).norm = y)
      (hu' : ((⟨t, 1⟩ : E) ^ p).im = 1 ∨ ((⟨t, 1⟩ : E) ^ p).im = -1) : False := by
    have hv : (t ^ 2 - t + 1) % 4 = 3 := by rw [← hbase, ← hu]; congr 1; simp [norm_def]; ring
    have hpar : t % 4 = 2 ∨ t % 4 = 3 := by
      by_contra! ha; have hr : t % 4 = 0 ∨ t % 4 = 1 := by omega
      rcases hr with h | h
      · have ht : t = 4 * (t / 4) := by omega
        nth_rw 1 [ht] at hv; nth_rw 2 [ht] at hv; ring_nf at hv; omega
      · have ht : t = 4 * (t / 4) + 1 := by omega
        nth_rw 1 [ht] at hv; nth_rw 2 [ht] at hv; ring_nf at hv; omega
    rcases hpar with h | h
    · have hrepr : 4 * (t / 4) + 2 = t := by omega
      have zz := prime_im_ne_unit (t / 4) p hp hp5
      simp only [hrepr] at zz; tauto
    · have hrepr : 4 * ((1 - t) / 4) + 2 = 1 - t := by omega
      have hh : (⟨1 - t, 1⟩ : E) = -star (⟨t, 1⟩ : E) := by
        ext <;> simp
        ring
      have zz := prime_im_ne_unit ((1 - t) / 4) p hp hp5
      simp only [hrepr, hh, hodd.neg_pow, ← star_pow, im_neg, im_star, neg_neg] at zz; tauto
  rcases hb' with rfl | rfl
  · exact main a hn' (.inl (by rw [hg]))
  · have hneg : (⟨-a, 1⟩ : E) = -(⟨a, -1⟩ : E) := by ext <;> simp
    apply main (-a) (by rw [hneg, QuadraticAlgebra.norm_neg, hn'])
    right; rw [hneg, hodd.neg_pow, hg, im_neg]
end MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted.PowerObstruction

namespace MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted.PowerObstruction

private def sf (x : ℤ) := x ^ 2 - x + 1

private lemma mod_sf {d x r : ℤ} (h : x ≡ r [ZMOD d]) : sf x ≡ sf r [ZMOD d] :=
  ((h.pow 2).sub h).add Int.ModEq.rfl

private lemma sylv_congr (S : ℕ → ℤ) (h0 : S 0 = 2) (hn : ∀ n, S (n + 1) = sf (S n)) :
    S 1 = 3 ∧ (∀ k, S (k + 1) ≡ 3 [ZMOD 4]) ∧ (∀ k, S (k + 2) ≡ 7 [ZMOD 9]) := by
  have h1 : S 1 = 3 := by rw [hn 0, h0]; decide
  have h2 : S 2 = 7 := by rw [hn 1, h1]; decide
  refine ⟨h1, ?_, ?_⟩
  · intro k; induction k with
    | zero => rw [zero_add, h1]
    | succ k ih => rw [hn]; exact (mod_sf ih).trans (by decide)
  · intro k; induction k with
    | zero => rw [zero_add, h2]
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, hn]; exact (mod_sf ih).trans (by decide)

private lemma pow_prime_form (a m : ℕ) (ha : 2 ≤ a) (hm : 2 ≤ m) :
    ∃ p y : ℕ, p.Prime ∧ 2 ≤ y ∧ a ^ m = y ^ p := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨k, hk⟩ := Nat.minFac_dvd m
  have hkp : k ≠ 0 := by intro h; simp [h] at hk; omega
  refine ⟨p, a ^ k, hp, ha.trans (Nat.le_self_pow (by omega) _), ?_⟩
  rw [hk, mul_comm, pow_mul]

/-- The recurrence and its initial value exclude perfect powers. -/
private theorem sylvester_not_power_of_rec (S : ℕ → ℕ) (h0 : S 0 = 2)
    (hn : ∀ n, (S (n + 1) : ℤ) = (S n : ℤ) ^ 2 - S n + 1) (n : ℕ) :
    ¬ ∃ a m : ℕ, 2 ≤ a ∧ 2 ≤ m ∧ S n = a ^ m := by
  rintro ⟨a, m, ha, hm, he⟩
  have hlow : 4 ≤ S n := by
    rw [he]; exact (show 4 ≤ a ^ 2 by nlinarith).trans (Nat.pow_le_pow_right (by omega) hm)
  let T (k : ℕ) := (S k : ℤ)
  obtain ⟨h1, h4, h9⟩ := sylv_congr T (by simp [T, h0]) hn
  match n with
  | 0 => omega
  | 1 => change (S 1 : ℤ) = 3 at h1; omega
  | k + 2 =>
    obtain ⟨p, y, hp, hy, hpow⟩ := pow_prime_form a m ha hm
    have eq : T (k + 2) = (y : ℤ) ^ p := by dsimp [T]; exact_mod_cast he.trans hpow
    have hm4 := h4 (k + 1); have hm9 := h9 k
    change T (k + 2) % 4 = 3 at hm4; change T (k + 2) % 9 = 7 at hm9
    by_cases hp2 : p = 2
    · rw [eq, hp2] at hm4
      have sqmod : (y : ℤ) ^ 2 ≡ ((y : ℤ) % 4) ^ 2 [ZMOD 4] := (Int.mod_modEq _ _).symm.pow 2
      change _ % 4 = _ % 4 at sqmod
      have hlt := Int.emod_lt_of_pos (y : ℤ) (by decide : (0 : ℤ) < 4)
      have hnn := Int.emod_nonneg (y : ℤ) (by decide : (4 : ℤ) ≠ 0)
      interval_cases h : (y : ℤ) % 4 <;> norm_num [h] at sqmod <;> omega
    by_cases hp3 : p = 3
    · rw [eq, hp3] at hm9
      have cubemod : (y : ℤ) ^ 3 ≡ ((y : ℤ) % 9) ^ 3 [ZMOD 9] := (Int.mod_modEq _ _).symm.pow 3
      change _ % 9 = _ % 9 at cubemod
      have hlt := Int.emod_lt_of_pos (y : ℤ) (by decide : (0 : ℤ) < 9)
      have hnn := Int.emod_nonneg (y : ℤ) (by decide : (9 : ℤ) ≠ 0)
      interval_cases h : (y : ℤ) % 9 <;> norm_num [h] at cubemod <;> omega
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      have hne : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
      omega
    have hstep : T (k + 2) = sf (T (k + 1)) := hn (k + 1)
    rw [hstep] at eq hm4 hm9
    have h3 : sf (T (k + 1)) % 3 = 1 := by omega
    exact no_big_prime (T (k + 1)) (y : ℤ) p hp hp5 (by exact_mod_cast hy) h3 hm4 eq
end MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted.PowerObstruction

namespace MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted

/-- **Sylvester numbers are not perfect powers.** Let $(S_n)_{n \ge 0}$ be the Sylvester
sequence, $S_0 = 2$ and $S_{n+1} = S_n^2 - S_n + 1$. For every $n$ there are no natural numbers
$a \ge 2$ and $m \ge 2$ with $S_n = a^m$.

Source: A. Makki Naciri, *A Note on Sylvester's Sequence*, INTEGERS 24 (2024), Article A117,
Proposition 3(a), p. 5, https://math.colgate.edu/~integers/y117/y117.pdf. -/
public theorem sylvester_not_perfect_power
    (n : ℕ) :
    ¬ ∃ a m : ℕ, 2 ≤ a ∧ 2 ≤ m ∧ sylvesterNumber n = a ^ m := by
  apply PowerObstruction.sylvester_not_power_of_rec sylvesterNumber rfl (fun k ↦ ?_) n
  rw [show sylvesterNumber (k + 1) = sylvesterNumber k ^ 2 - sylvesterNumber k + 1 from
    Nat.generalizedSylvester_succ 1 k, Nat.cast_add,
    Int.ofNat_sub (Nat.le_self_pow two_ne_zero _), Nat.cast_pow, Nat.cast_one]

end MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted
