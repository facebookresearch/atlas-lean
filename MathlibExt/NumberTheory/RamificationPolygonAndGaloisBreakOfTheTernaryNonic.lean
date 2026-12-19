/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# The one-segment ramification polygon of a nonic over the ternary local field
-/

namespace TernaryNonic
open Polynomial Finset
private noncomputable def F (R : Type*) [CommRing R] : R[X] :=
  X ^ 9 + 9 * X ^ 2 + 3

private lemma deg {R : Type*} [CommRing R] [Nontrivial R] : (F R).natDegree = 9 := by
  unfold F; compute_degree!

private lemma mon {R : Type*} [CommRing R] [Nontrivial R] : (F R).Monic := by
  unfold F
  monicity!

private lemma irreducibleNonic : Irreducible (F ℚ_[3]) := by
  have prime : Prime (3 : ℤ_[3]) := PadicInt.prime_p
  have eis : (F ℤ_[3]).IsEisensteinAt (Ideal.span {(3 : ℤ_[3])}) := by
    refine
      ⟨by
        rw [mon.leadingCoeff, Ideal.mem_span_singleton]
        exact prime.not_isUnit ∘ isUnit_of_dvd_one, ?_, ?_⟩
    · intro j hj; rw [deg] at hj
      interval_cases j <;>
        norm_num [F, coeff_add, coeff_X_pow, coeff_ofNat_mul,
          show (3 : ℤ_[3][X]) = C 3 from (map_ofNat C 3).symm, Ideal.mem_span_singleton]
      exact ⟨3, by norm_num⟩
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp only [F, coeff_add, coeff_X_pow, coeff_ofNat_mul,
        show (3 : ℤ_[3][X]) = C 3 from (map_ofNat C 3).symm, coeff_C]
      norm_num; intro d; apply prime.not_isUnit; apply isUnit_of_dvd_one
      obtain ⟨z, e⟩ := d
      exact
        ⟨z, by
          apply mul_left_cancel₀ (by norm_num : (3 : ℤ_[3]) ≠ 0)
          linear_combination e⟩
  have ir :=
    eis.irreducible
      ((Ideal.span_singleton_prime (by norm_num : (3 : ℤ_[3]) ≠ 0)).mpr prime)
      mon.isPrimitive (by rw [deg]; decide)
  simpa [F, map_ofNat] using
    (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[3])).mp ir

private def coeffs {K : Type*} [Field K] (a : K) : Fin 9 → K :=
  ![9 * a ^ 8 + 18 * a, 36 * a ^ 7 + 9, 84 * a ^ 6, 126 * a ^ 5, 126 * a ^ 4, 84 * a ^ 3,
    36 * a ^ 2, 9 * a, 1]

private def ordinates : Fin 9 → ℤ :=
  ![19, 18, 15, 23, 22, 12, 20, 19, 0]

private lemma expand {K : Type*} [Field K] (a x : K) :
    (a + x) ^ 9 + 9 * (a + x) ^ 2 + 3 - (a ^ 9 + 9 * a ^ 2 + 3) =
      x * ∑ i : Fin 9, coeffs a i * x ^ i.val :=
  by simp [Fin.sum_univ_succ, coeffs]; ring

private lemma heights {K : Type*} [Field K] [CharZero K] (a : K) (na : a ≠ 0) (v : K → ℤ)
    (a1 : v a = 1) (mul : ∀ x y : K, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y)
    (pow : ∀ (x : K) (k : ℕ), x ≠ 0 → v (x ^ k) = k * v x)
    (add : ∀ x y : K, v x ≠ v y → x ≠ 0 → y ≠ 0 → v (x + y) = min (v x) (v y))
    (ints : ∀ n : ℕ, 0 < n → v (n : K) = 9 * (padicValNat 3 n : ℤ)) :
    ∀ i : Fin 9, v (coeffs a i) = ordinates i := by
  have c (n k : ℕ) (hn : 0 < n) : v ((n : K) * a ^ k) = 9 * (padicValNat 3 n : ℤ) + k := by
    rw [mul _ _ (by exact_mod_cast hn.ne') (pow_ne_zero _ na), ints n hn, pow _ _ na, a1,
      mul_one]
  have a' (n : ℕ) (hn : 0 < n) : v ((n : K) * a) = 9 * (padicValNat 3 n : ℤ) + 1 := by
    simpa only [pow_one, Nat.cast_one] using c n 1 hn
  have n9 : v (9 : K) = 18 := (ints 9 (by decide)).trans (by decide +kernel)
  have low : v (9 * a ^ 8 + 18 * a) = 19 := by
    have x := c 9 8 (by decide)
    have y := a' 18 (by decide)
    norm_num [show padicValNat 3 9 = 2 by decide +kernel,
      show padicValNat 3 18 = 2 by decide +kernel] at x y
    rw [add _ _ (by omega) (mul_ne_zero (by norm_num) (pow_ne_zero _ na))
        (mul_ne_zero (by norm_num) na),
      x, y]
    decide
  have next : v (36 * a ^ 7 + 9) = 18 := by
    have x := c 36 7 (by decide)
    norm_num [show padicValNat 3 36 = 2 by decide +kernel] at x
    rw [add _ _ (by omega) (mul_ne_zero (by norm_num) (pow_ne_zero _ na)) (by norm_num),
      x, n9]
    decide
  intro i; fin_cases i
  · exact low
  · exact next
  · exact
      (c 84 6 (by decide)).trans (by decide +kernel : 9 * (padicValNat 3 84 : ℤ) + 6 = 15)
  · exact
      (c 126 5 (by decide)).trans
        (by decide +kernel : 9 * (padicValNat 3 126 : ℤ) + 5 = 23)
  · exact
      (c 126 4 (by decide)).trans
        (by decide +kernel : 9 * (padicValNat 3 126 : ℤ) + 4 = 22)
  · exact
      (c 84 3 (by decide)).trans (by decide +kernel : 9 * (padicValNat 3 84 : ℤ) + 3 = 12)
  · exact
      (c 36 2 (by decide)).trans (by decide +kernel : 9 * (padicValNat 3 36 : ℤ) + 2 = 20)
  · exact
      (a' 9 (by decide)).trans (by decide +kernel : 9 * (padicValNat 3 9 : ℤ) + 1 = 19)
  · change v 1 = 0
    simpa only [Nat.cast_one] using
      (ints 1 (by decide)).trans (by decide +kernel : 9 * (padicValNat 3 1 : ℤ) = 0)

private lemma newton (s : ℚ)
    (repeatMin :
      ∃ i j : Fin 9,
        i ≠ j ∧
          (∀ k : Fin 9, (ordinates i : ℚ) + i.val * s ≤ (ordinates k : ℚ) + k.val * s) ∧
            (∀ k : Fin 9,
              (ordinates j : ℚ) + j.val * s ≤ (ordinates k : ℚ) + k.val * s)) :
    s = 19 / 8 := by
  have uniq (s : ℚ) (h : s < 19 / 8) (i : Fin 9)
    (min : ∀ k : Fin 9, (ordinates i : ℚ) + i.val * s ≤ (ordinates k : ℚ) + k.val * s) :
    i = 8 := by
    have hi := min 8
    fin_cases i <;> norm_num [ordinates] at hi ⊢ <;> linarith
  have uniq' (s : ℚ) (h : 19 / 8 < s) (i : Fin 9)
    (min : ∀ k : Fin 9, (ordinates i : ℚ) + i.val * s ≤ (ordinates k : ℚ) + k.val * s) :
    i = 0 := by
    have hi := min 0
    fin_cases i <;> norm_num [ordinates] at hi ⊢ <;> linarith
  obtain ⟨i, j, ne, a, b⟩ := repeatMin; rcases lt_trichotomy s (19 / 8) with h | h | h
  · exact (ne ((uniq s h i a).trans (uniq s h j b).symm)).elim
  · exact h
  · exact (ne ((uniq' s h i a).trans (uniq' s h j b).symm)).elim

private lemma ramification (e : ℕ) (ep : 0 < e) (cap : e ≤ 72) (w : Fin 9 → Fin 9 → ℤ)
    (data :
      ∀ i j : Fin 9,
        i ≠ j →
          let s : ℚ := 9 * (w i j : ℚ) / e
          ∃ u v : Fin 9,
            u ≠ v ∧
              (∀ k : Fin 9,
                  (ordinates u : ℚ) + u.val * s ≤ (ordinates k : ℚ) + k.val * s) ∧
                (∀ k : Fin 9,
                  (ordinates v : ℚ) + v.val * s ≤ (ordinates k : ℚ) + k.val * s))
    (r : ℕ → Subgroup (Equiv.Perm (Fin 9))) (down : Antitone r)
    (inert : Nat.card (r 0) = e)
    (wild : ∃ k t : ℕ, Nat.card (r 1) = 3 ^ k ∧ ¬3 ∣ t ∧ e = 3 ^ k * t)
    (cmp :
      ∀ n : ℕ,
        0 < n →
          ∀ σ ∈ r 1, σ ∈ r n ↔ ∀ j : Fin 9, σ j ≠ j → (n : ℤ) ≤ w j (σ j) - (e / 9 : ℕ)) :
    e = 72 ∧
      (∀ i j, i ≠ j → w i j = 19 ∧ (w i j : ℚ) / e = 19 / 72) ∧
        Nat.card (r 1) = 9 ∧
          (∀ n : ℕ, 1 ≤ n → n ≤ 11 → r n = r 1) ∧
            (∀ n : ℕ, 11 < n → r n = ⊥) ∧
              (11 * (Nat.card (r 1) : ℚ) / Nat.card (r 0) = 11 / 8) ∧
                (1 + 11 * (Nat.card (r 1) : ℚ) / Nat.card (r 0) = 19 / 8) ∧
                  (Nat.card (r 0) - 1 + 11 * (Nat.card (r 1) - 1) = 159) ∧
                    ((Nat.card (r 0) - 1 + 11 * (Nat.card (r 1) - 1) : ℚ) /
                        Nat.card (r 0) =
                      53 / 24) := by
  have rel (i j : Fin 9) (h : i ≠ j) : 72 * w i j = 19 * (e : ℤ) := by
    have eq := newton (9 * (w i j : ℚ) / e) (data i j h)
    have en : (e : ℚ) ≠ 0 := by exact_mod_cast ep.ne'
    field_simp [en] at eq
    have eq' : (72 : ℚ) * (w i j : ℚ) = 19 * e := by linarith
    exact_mod_cast eq'
  have one := rel 0 1 (by decide)
  have k : (e : ℤ) = 72 * (19 * w 0 1 - 5 * (e : ℤ)) := by linear_combination -19 * one
  have sz : e = 72 := by omega
  rw [sz] at rel inert wild cmp ⊢
  have values (i j : Fin 9) (h : i ≠ j) : w i j = 19 := by have := rel i j h; omega
  obtain ⟨a, t, ord, ht, fact⟩ := wild; have dv : 3 ^ a ∣ 72 := ⟨t, fact⟩
  have le : a ≤ 3 := by
    by_contra! no
    have large : 81 ≤ 3 ^ a :=
      Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 4 ≤ a)
    have := Nat.le_of_dvd (by decide : 0 < 72) dv; omega
  have ca : a = 2 := by interval_cases a <;> norm_num at fact ⊢ <;> omega
  have n9 : Nat.card (r 1) = 9 := by rw [ord, ca]; decide
  refine
    ⟨rfl, fun i j h => ⟨values i j h, by rw [values i j h]; norm_num⟩, n9, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
  · intro n lo hi; apply le_antisymm (down lo); intro σ h; apply (cmp n lo σ h).mpr
    intro j hj; rw [values _ _ hj.symm]; omega
  · intro n lo; rw [eq_bot_iff]; intro σ h
    have bound : ∀ j : Fin 9, σ j ≠ j → (n : ℤ) ≤ w j (σ j) - (72 / 9 : ℕ) :=
      (cmp n (by omega) σ (down (by omega : 1 ≤ n) h)).mp h
    change σ = 1; apply Equiv.ext; intro j; change σ j = j; by_contra ne
    have b := bound j ne; rw [values _ _ (Ne.symm ne)] at b; omega
  all_goals norm_num [inert, n9]

/-- **The ramification polygon of the ternary nonic.**
Let $a$ be a root of $X^9+9X^2+3$ over the ternary local field. Normalize the
valuation on its Eisenstein extension by $v(a)=1$. The nine coefficients
of the difference quotient have valuations $19,18,15,23,22,12,20,19,0$.
The constant coefficient is the derivative at $a$. Use the monogenic
different formula for the field discriminant exponent. The polygon has
one segment, giving valuation $19/72$ for each root difference on the
scale where three has valuation one.

For the normal closure assume the inertia order is at most 72. Use the
Newton comparison that a root makes the minimum of the weighted coefficient
valuations occur at least twice. Use the wild Sylow order and the lower-group
test on differences of roots: on the integral closure scale, subtract the
root valuation from the valuation of its difference under a wild element.
This test uses that the root valuation eight is prime to three. Then the
inertia order is exactly 72, wild inertia has order nine, and all its
nonidentity elements have lower break eleven. Herbrand numbering gives
upper break $11/8$, hence shifted slope $19/8$ of multiplicity two.
The different exponent is 159 and the Galois mean slope is $53/24$.

Source: J. W. Jones and D. P. Roberts, [A database of local fields](https://arxiv.org/pdf/math/0309309#page=10),
§§3.5–3.6 and Table 4.1, pp. 7–8 and 10. The nonic and inertia comparison
come from the local field data; the polygon and breaks are computed here. -/
public theorem ramification_polygon_and_galois_break_of_the_ternary_nonic :
    Irreducible (X ^ 9 + 9 * X ^ 2 + 3 : ℚ_[3][X]) ∧
      (∀ {K : Type*} [Field K] [CharZero K] (a : K),
          a ≠ 0 →
            let A : Fin 9 → K :=
              ![9 * a ^ 8 + 18 * a, 36 * a ^ 7 + 9, 84 * a ^ 6, 126 * a ^ 5, 126 * a ^ 4,
                84 * a ^ 3, 36 * a ^ 2, 9 * a, 1]
            (∀ x : K,
                (a + x) ^ 9 + 9 * (a + x) ^ 2 + 3 - (a ^ 9 + 9 * a ^ 2 + 3) =
                  x * ∑ i : Fin 9, A i * x ^ i.val) ∧
              ∀ v : K → ℤ,
                v a = 1 →
                  (∀ x y : K, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y) →
                    (∀ x : K, ∀ k : ℕ, x ≠ 0 → v (x ^ k) = k * v x) →
                      (∀ x y : K,
                          v x ≠ v y → x ≠ 0 → y ≠ 0 → v (x + y) = min (v x) (v y)) →
                        (∀ n : ℕ, 0 < n → v (n : K) = 9 * (padicValNat 3 n : ℤ)) →
                          ∀ i : Fin 9,
                            v (A i) =
                              (![19, 18, 15, 23, 22, 12, 20, 19, 0] : Fin 9 → ℤ) i) ∧
        ∀ (e : ℕ),
          0 < e →
            e ≤ 72 →
              ∀ w : Fin 9 → Fin 9 → ℤ,
                (∀ i j,
                    i ≠ j →
                      let y : Fin 9 → ℤ := ![19, 18, 15, 23, 22, 12, 20, 19, 0]
                      let s : ℚ := 9 * (w i j : ℚ) / e
                      ∃ a b : Fin 9,
                        a ≠ b ∧
                          (∀ k : Fin 9, (y a : ℚ) + a.val * s ≤ (y k : ℚ) + k.val * s) ∧
                            (∀ k : Fin 9,
                              (y b : ℚ) + b.val * s ≤ (y k : ℚ) + k.val * s)) →
                  ∀ r : ℕ → Subgroup (Equiv.Perm (Fin 9)),
                    Antitone r →
                      Nat.card (r 0) = e →
                        (∃ k t : ℕ, Nat.card (r 1) = 3 ^ k ∧ ¬3 ∣ t ∧ e = 3 ^ k * t) →
                          (∀ n : ℕ,
                              0 < n →
                                ∀ σ ∈ r 1,
                                  (σ ∈ r n ↔
                                    ∀ j : Fin 9,
                                      σ j ≠ j → (n : ℤ) ≤ w j (σ j) - (e / 9 : ℕ))) →
                            e = 72 ∧
                              (∀ i j, i ≠ j → w i j = 19 ∧ (w i j : ℚ) / e = 19 / 72) ∧
                                Nat.card (r 1) = 9 ∧
                                  (∀ n : ℕ, 1 ≤ n → n ≤ 11 → r n = r 1) ∧
                                    (∀ n : ℕ, 11 < n → r n = ⊥) ∧
                                      (11 * (Nat.card (r 1) : ℚ) / Nat.card (r 0) =
                                          11 / 8) ∧
                                        (1 + 11 * (Nat.card (r 1) : ℚ) / Nat.card (r 0) =
                                            19 / 8) ∧
                                          (Nat.card (r 0) - 1 +
                                                11 * (Nat.card (r 1) - 1) =
                                              159) ∧
                                            ((Nat.card (r 0) - 1 +
                                                    11 * (Nat.card (r 1) - 1) :
                                                  ℚ) /
                                                Nat.card (r 0) =
                                              53 / 24) := by
  refine ⟨irreducibleNonic, ?_, ?_⟩
  · intro K _ _ a na _; exact ⟨expand a, fun v hp m p ad n => heights a na v hp m p ad n⟩
  · exact ramification


end TernaryNonic
