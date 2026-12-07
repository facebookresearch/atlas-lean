/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.LinearCombination

/-!
# Multiplicativity of sequences satisfying the Hecke relations

Let `a : ℕ → R` with `a 1 = 1` satisfy, for every prime `p` and every `n`,
`a (p n) = a p · a n - c p · a (n / p)`, the last term read as `0` when `p ∤ n`. This is the form of
the Hecke relations for the coefficients of a primitive form, with `c p = ε(p) p^(k-1)` for
`p ∤ N` and `c p = 0` for `p ∣ N`.

* `MetaMathlibExt.HeckeRecursion.mul_of_coprime`: `a (m n) = a m · a n` for coprime `m` and `n`;
* `MetaMathlibExt.HeckeRecursion.mk_pow_mul`: `(∑_r a (p^r) X^r) (1 - a p X + c p X^2) = 1`;
* `MetaMathlibExt.hecke_relations_multiplicative`: both, for the relations of a primitive form of
  level `N`, weight `k` and character `ε`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, formulas (1.6.1), (1.6.2) and (1.7.1)–(1.7.2), p. 509.
-/

@[expose] public section

set_option autoImplicit false

open PowerSeries

namespace MetaMathlibExt.HeckeRecursion

variable {R : Type*} [CommRing R] {a c : ℕ → R}

/-- **Prime powers split off a cofactor prime to `p`.** Let `R` be a commutative ring and let
`a : ℕ → R` and `c : ℕ → R` with `a 1 = 1` satisfy, for every prime `p` and every `n`,
`a (p n) = a p · a n - c p · a (n / p)`, the last term read as `0` when `p ∤ n`. Then for a prime
`p` and a natural number `n` not divisible by `p`, `a (p^r n) = a (p^r) · a n` for every `r`. -/
theorem pow_mul_of_not_dvd (h1 : a 1 = 1)
    (h : ∀ p n : ℕ, p.Prime → a (p * n) = a p * a n - c p * if p ∣ n then a (n / p) else 0)
    {p n : ℕ} (hp : p.Prime) (hpn : ¬p ∣ n) (r : ℕ) :
    a (p ^ r * n) = a (p ^ r) * a n := by
  have hdiv : ∀ m : ℕ, p * m / p = m := fun m => Nat.mul_div_cancel_left m hp.pos
  have key : ∀ r : ℕ, a (p ^ r * n) = a (p ^ r) * a n ∧
      a (p ^ (r + 1) * n) = a (p ^ (r + 1)) * a n := by
    intro r
    induction r with
    | zero =>
      refine ⟨by simp [h1], ?_⟩
      rw [zero_add, pow_one, h p n hp]
      simp only [hpn, ↓reduceIte, mul_zero, sub_zero]
    | succ r ih =>
      refine ⟨ih.2, ?_⟩
      have e1 : p ^ (r + 1 + 1) * n = p * (p ^ (r + 1) * n) := by ring
      have e2 : p ^ (r + 1 + 1) = p * p ^ (r + 1) := by ring
      have d1 : p ∣ p ^ (r + 1) * n := Dvd.dvd.mul_right (dvd_pow_self p r.succ_ne_zero) n
      have d2 : p ∣ p ^ (r + 1) := dvd_pow_self p r.succ_ne_zero
      have q1 : p ^ (r + 1) * n / p = p ^ r * n := by
        rw [show p ^ (r + 1) * n = p * (p ^ r * n) by ring, hdiv]
      have q2 : p ^ (r + 1) / p = p ^ r := by
        rw [show p ^ (r + 1) = p * p ^ r by ring, hdiv]
      rw [e1, e2, h p _ hp, h p _ hp]
      simp only [d1, d2, ↓reduceIte]
      rw [q1, q2, ih.1, ih.2]
      ring
  exact (key r).1

/-- **Multiplicativity from the Hecke relations.** Let `R` be a commutative ring and let
`a : ℕ → R` and `c : ℕ → R` with `a 1 = 1` satisfy, for every prime `p` and every `n`,
`a (p n) = a p · a n - c p · a (n / p)`, the last term read as `0` when `p ∤ n`. Then
`a (m n) = a m · a n` for coprime `m` and `n`. -/
theorem mul_of_coprime (h1 : a 1 = 1)
    (h : ∀ p n : ℕ, p.Prime → a (p * n) = a p * a n - c p * if p ∣ n then a (n / p) else 0)
    {m n : ℕ} (hmn : m.Coprime n) : a (m * n) = a m * a n := by
  induction m using Nat.recOnPosPrimePosCoprime generalizing n with
  | prime_pow p r hp hr =>
    have hpn : ¬p ∣ n := (Nat.Prime.coprime_iff_not_dvd hp).1
      ((Nat.coprime_pow_left_iff hr p n).1 hmn)
    exact pow_mul_of_not_dvd h1 h hp hpn r
  | zero =>
    rw [Nat.coprime_zero_left] at hmn
    subst hmn
    rw [h1, mul_one, mul_one]
  | one => rw [one_mul, h1, one_mul]
  | coprime x y _ _ hxy ihx ihy =>
    have hxn : x.Coprime n := Nat.Coprime.coprime_mul_right hmn
    have hyn : y.Coprime n := Nat.Coprime.coprime_mul_left hmn
    rw [mul_assoc, ihx (Nat.Coprime.mul_right hxy hxn), ihy hyn, ihx hxy, mul_assoc]

/-- **The local factor from the Hecke relations.** Under the hypotheses of `mul_of_coprime`, for a
prime `p`, `(∑_r a (p^r) X^r) (1 - a p X + c p X^2) = 1` as formal power series. -/
theorem mk_pow_mul (h1 : a 1 = 1)
    (h : ∀ p n : ℕ, p.Prime → a (p * n) = a p * a n - c p * if p ∣ n then a (n / p) else 0)
    {p : ℕ} (hp : p.Prime) :
    mk (fun r => a (p ^ r)) * (1 - C (a p) * X + C (c p) * X ^ 2) = 1 := by
  have hS : mk (fun r => a (p ^ r)) * (1 - C (a p) * X + C (c p) * X ^ 2) =
      mk (fun r => a (p ^ r)) - C (a p) * (X ^ 1 * mk (fun r => a (p ^ r))) +
        C (c p) * (X ^ 2 * mk (fun r => a (p ^ r))) := by ring
  rw [hS]
  ext r
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_one]
  rcases r with _ | _ | r
  · simp [h1]
  · simp [h1]
  · have e : p ^ (r + 1 + 1) = p * p ^ (r + 1) := by ring
    have d : p ∣ p ^ (r + 1) := dvd_pow_self p r.succ_ne_zero
    have q : p ^ (r + 1) / p = p ^ r := by
      rw [show p ^ (r + 1) = p * p ^ r by ring, Nat.mul_div_cancel_left _ hp.pos]
    simp only [show ¬r + 1 + 1 = 0 by omega, show 1 ≤ r + 1 + 1 by omega,
      show 2 ≤ r + 1 + 1 by omega, ite_true, ite_false]
    rw [show r + 1 + 1 - 1 = r + 1 by omega, show r + 1 + 1 - 2 = r by omega, e, h p _ hp]
    simp only [d, ↓reduceIte]
    rw [q]
    ring

end MetaMathlibExt.HeckeRecursion

namespace MetaMathlibExt

open HeckeRecursion

variable {R : Type*} [CommRing R]

/-- **The Hecke relations of a primitive form give multiplicativity and the local factors.** Let
`R` be a commutative ring, `N` and `k` natural numbers, and `ε : ℕ → R` and `a : ℕ → R` with
`a 1 = 1`, such that for every `n`,
* `a (p n) = a p · a n - ε p · p^(k-1) · a (n / p)` for every prime `p ∤ N`, and
* `a (p n) = a p · a n` for every prime `p ∣ N`,

the term `a (n / p)` read as `0` when `p ∤ n`, and `k - 1` the subtraction of natural numbers, so
`0` when `k = 0`. Then `a (m n) = a m · a n` for coprime `m` and `n`, and, as formal power series
over `R`,
`∑_r a (p^r) X^r = 1 / (1 - a p X + ε p · p^(k-1) X^2)` for every prime `p ∤ N` and
`∑_r a (p^r) X^r = 1 / (1 - a p X)` for every prime `p ∣ N`, stated by multiplying out.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
(1974), 507–530, formulas (1.6.1), (1.6.2) and (1.7.1)–(1.7.2), p. 509, for the relations and the
Euler product of a primitive form. -/
theorem hecke_relations_multiplicative (N k : ℕ) (ε a : ℕ → R) (h1 : a 1 = 1)
    (hT : ∀ p n : ℕ, p.Prime → ¬p ∣ N →
      a (p * n) = a p * a n - ε p * (p : R) ^ (k - 1) * if p ∣ n then a (n / p) else 0)
    (hU : ∀ p n : ℕ, p.Prime → p ∣ N → a (p * n) = a p * a n) :
    (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ N →
        mk (fun r => a (p ^ r)) * (1 - C (a p) * X + C (ε p * (p : R) ^ (k - 1)) * X ^ 2) = 1) ∧
      ∀ p : ℕ, p.Prime → p ∣ N → mk (fun r => a (p ^ r)) * (1 - C (a p) * X) = 1 := by
  set c : ℕ → R := fun p => if p ∣ N then 0 else ε p * (p : R) ^ (k - 1) with hc
  have h : ∀ p n : ℕ, p.Prime →
      a (p * n) = a p * a n - c p * if p ∣ n then a (n / p) else 0 := by
    intro p n hp
    by_cases hpN : p ∣ N
    · simp [hc, hpN, hU p n hp hpN]
    · simp only [hc, hpN, ↓reduceIte]
      exact hT p n hp hpN
  refine ⟨fun m n hmn => mul_of_coprime h1 h hmn, fun p hp hpN => ?_, fun p hp hpN => ?_⟩
  · have := mk_pow_mul h1 h hp
    simpa only [hc, hpN, ↓reduceIte] using this
  · have := mk_pow_mul h1 h hp
    simpa only [hc, hpN, ↓reduceIte, map_zero, zero_mul, add_zero] using this

end MetaMathlibExt
