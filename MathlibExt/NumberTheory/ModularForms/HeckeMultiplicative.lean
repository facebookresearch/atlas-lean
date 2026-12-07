/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Nat.GCD.BigOperators
public import MathlibExt.NumberTheory.ArithmeticFunction.PrimePowerValues

/-!
# Multiplicativity of the coefficients of a Hecke eigenform

* `MetaMathlibExt.HeckeMultiplicative.exists_mul_eq_mul_heckeMult`: if coefficients `c` satisfying
  the recurrence of the Hecke operators `T_p`, `p ∤ N`, have `c n₀ ≠ 0` for some `n₀ ≠ 0`, then
  there is `m ≠ 0`, all of whose prime factors divide `N`, with `c m ≠ 0` and
  `c (m n) = c m · Λ(n)` for every `n ≠ 0` prime to `N`. Here `Λ` is multiplicative, and
  `Λ(p ^ r) = heckeSeq (a p) (b p) r` is given by the recurrence `h_0 = 1`, `h_1 = a_p`,
  `h_{r+2} = a_p h_{r+1} - b_p h_r`.
-/

@[expose] public section

namespace MetaMathlibExt.HeckeMultiplicative

-- The sequence `h 0 = 1`, `h 1 = x`, `h (r + 2) = x h (r + 1) - y h r`.
def heckeSeq {R : Type*} [CommRing R] (x y : R) : ℕ → R
  | 0 => 1
  | 1 => x
  | r + 2 => x * heckeSeq x y (r + 1) - y * heckeSeq x y r

-- The multiplicative function with `Λ (p ^ r) = heckeSeq (a p) (b p) r`, and `Λ 0 = 1`.
noncomputable def heckeMult {R : Type*} [CommRing R] (a b : ℕ → R) (n : ℕ) : R :=
  n.factorization.prod fun p r ↦ heckeSeq (a p) (b p) r

variable {R : Type*} [CommRing R] (a b : ℕ → R)

/-- **`heckeMult` is the prime-power extension of `heckeSeq`.** For `n ≠ 0`, `heckeMult a b n` is
the value at `n` of the multiplicative arithmetic function `ArithmeticFunction.ofPrimePowerValues`
that takes the value `heckeSeq (a p) (b p) r` at `p ^ r`, for every prime `p` and `r ≠ 0`. At `0`
the two differ: `heckeMult a b 0 = 1`, while an arithmetic function vanishes at `0`. -/
theorem heckeMult_eq_ofPrimePowerValues {n : ℕ} (hn : n ≠ 0) :
    heckeMult a b n =
      ArithmeticFunction.ofPrimePowerValues (fun p r ↦ heckeSeq (a p) (b p) r) n :=
  (ArithmeticFunction.ofPrimePowerValues_apply_of_ne_zero _ hn).symm

theorem heckeMult_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) :
    heckeMult a b (m * n) = heckeMult a b m * heckeMult a b n := by
  rw [heckeMult_eq_ofPrimePowerValues a b (mul_ne_zero hm hn),
    heckeMult_eq_ofPrimePowerValues a b hm, heckeMult_eq_ofPrimePowerValues a b hn]
  exact (ArithmeticFunction.isMultiplicative_ofPrimePowerValues _).map_mul_of_coprime h

theorem heckeMult_prime_pow {p : ℕ} (hp : p.Prime) (r : ℕ) :
    heckeMult a b (p ^ r) = heckeSeq (a p) (b p) r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [heckeMult, heckeSeq]
  · rw [heckeMult_eq_ofPrimePowerValues a b (pow_ne_zero _ hp.ne_zero),
      ArithmeticFunction.ofPrimePowerValues_prime_pow _ hp hr]

-- `heckeSeq (l + m) (l m) r = ∑_{i ≤ r} l ^ i m ^ (r - i)`, the complete homogeneous sum.
theorem heckeSeq_add_mul (l m : R) (r : ℕ) :
    heckeSeq (l + m) (l * m) r = ∑ i ∈ Finset.range (r + 1), l ^ i * m ^ (r - i) := by
  set T : ℕ → R := fun r ↦ ∑ i ∈ Finset.range (r + 1), l ^ i * m ^ (r - i)
  have hT : ∀ r, T (r + 1) = l ^ (r + 1) + m * T r := fun r ↦ by
    simp only [T]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [show r + 1 - i = r - i + 1 by omega, pow_succ]
    ring
  have key : ∀ r, heckeSeq (l + m) (l * m) r = T r ∧
      heckeSeq (l + m) (l * m) (r + 1) = T (r + 1) := by
    intro r
    induction r with
    | zero => refine ⟨by simp [heckeSeq, T], ?_⟩; rw [hT]; simp [heckeSeq, T]
    | succ r ih =>
      refine ⟨ih.2, ?_⟩
      rw [heckeSeq, ih.1, ih.2, hT (r + 1), hT r]
      ring
  exact (key r).1

-- The recurrence of the `q`-coefficients of an eigenform of the `T_p`, `p ∤ N`.
def IsHeckeRec (N : ℕ) (c : ℕ → R) : Prop :=
  ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, c (p * n) + b p * (if p ∣ n then c (n / p) else 0) = a p * c n

variable {a b}

-- Along the powers of a prime `p ∤ N m`: `c (m p ^ r) = c m · heckeSeq (a p) (b p) r`.
theorem mul_prime_pow {N : ℕ} {c : ℕ → R} (hc : IsHeckeRec a b N c) {p : ℕ} (hp : p.Prime)
    (hpN : ¬p ∣ N) {m : ℕ} (hpm : ¬p ∣ m) (r : ℕ) :
    c (m * p ^ r) = c m * heckeSeq (a p) (b p) r := by
  have key : ∀ r, c (m * p ^ r) = c m * heckeSeq (a p) (b p) r ∧
      c (m * p ^ (r + 1)) = c m * heckeSeq (a p) (b p) (r + 1) := by
    intro r
    induction r with
    | zero =>
      refine ⟨by simp [heckeSeq], ?_⟩
      have h := hc p hp hpN m
      rw [ite_eq_right_iff.2 (fun h' ↦ absurd h' hpm), mul_zero, add_zero] at h
      rw [zero_add, pow_one, mul_comm m p, h, heckeSeq, mul_comm]
    | succ r ih =>
      refine ⟨ih.2, ?_⟩
      have h := hc p hp hpN (m * p ^ (r + 1))
      have hdvd : p ∣ m * p ^ (r + 1) := Dvd.dvd.mul_left (dvd_pow_self p (Nat.succ_ne_zero r)) m
      rw [ite_eq_left_iff.2 (fun h' ↦ absurd hdvd h')] at h
      have h1 : p * (m * p ^ (r + 1)) = m * p ^ (r + 1 + 1) := by ring
      have h2 : m * p ^ (r + 1) / p = m * p ^ r := by
        rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hp.pos]
      rw [h1, h2] at h
      rw [heckeSeq, eq_sub_of_add_eq h, ih.1, ih.2]
      ring
  exact (key r).1

-- **Multiplicativity.** For `n ≠ 0` prime to `N` and to `m`: `c (m n) = c m · Λ n`.
theorem mul_eq_mul_heckeMult {N : ℕ} {c : ℕ → R} (hc : IsHeckeRec a b N c) (m : ℕ) :
    ∀ n : ℕ, n ≠ 0 → n.Coprime N → n.Coprime m → c (m * n) = c m * heckeMult a b n := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime generalizing m with
  | prime_pow p r hp hr =>
    intro _ hN hm
    have hpN : ¬p ∣ N := fun h ↦ (Nat.Prime.coprime_iff_not_dvd hp).1
      (Nat.Coprime.coprime_dvd_left (dvd_pow_self p hr.ne') hN) h
    have hpm : ¬p ∣ m := fun h ↦ (Nat.Prime.coprime_iff_not_dvd hp).1
      (Nat.Coprime.coprime_dvd_left (dvd_pow_self p hr.ne') hm) h
    rw [heckeMult_prime_pow a b hp, mul_prime_pow hc hp hpN hpm]
  | zero => intro h; exact absurd rfl h
  | one => intro _ _ _; simp [heckeMult]
  | coprime u v hu hv huv ihu ihv =>
    intro _ hN hm
    have hu0 : u ≠ 0 := by omega
    have hv0 : v ≠ 0 := by omega
    rw [← mul_assoc, ihv (m * u) hv0 (Nat.Coprime.coprime_mul_left hN)
      (Nat.Coprime.mul_right (Nat.Coprime.coprime_mul_left hm) huv.symm),
      ihu m hu0 (Nat.Coprime.coprime_mul_right hN) (Nat.Coprime.coprime_mul_right hm),
      heckeMult_mul a b hu0 hv0 huv, mul_assoc]

-- `n₀ ≠ 0` is `m n'` with every prime factor of `m` dividing `N` and `n'` prime to `N`.
theorem exists_mul_coprime {N n₀ : ℕ} (hn₀ : n₀ ≠ 0) :
    ∃ m n' : ℕ, n₀ = m * n' ∧ (∀ p : ℕ, p.Prime → p ∣ m → p ∣ N) ∧ n'.Coprime N := by
  classical
  set f := n₀.factorization
  refine ⟨(f.filter (· ∣ N)).prod (· ^ ·), (f.filter fun p ↦ ¬p ∣ N).prod (· ^ ·), ?_, ?_, ?_⟩
  · rw [Finsupp.prod_filter_mul_prod_filter_not, Nat.prod_factorization_pow_eq_self hn₀]
  · intro q hq hqm
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hq) _).1 hqm
    rw [Finsupp.support_filter, Finset.mem_filter, Nat.support_factorization] at hp
    rw [(Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hp.1)).1
      (Prime.dvd_of_dvd_pow (Nat.Prime.prime hq) hqp)]
    exact hp.2
  · refine Nat.Coprime.prod_left fun p hp ↦ ?_
    rw [Finsupp.support_filter, Finset.mem_filter, Nat.support_factorization] at hp
    exact Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hp.1)).2 hp.2)

-- A number prime to `N` is prime to every `m` whose prime factors divide `N`.
theorem coprime_of_coprime {N m n : ℕ} (hm : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ N)
    (hn : n.Coprime N) : n.Coprime m :=
  Nat.coprime_of_dvd fun p hp hpn hpm ↦
    (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.Coprime.coprime_dvd_left hpn hn) (hm p hp hpm)

/-- **Hecke eigenvalues make the coefficients multiplicative.** Let `c : ℕ → R` satisfy
`c (p n) + b p · c (n / p) = a p · c n` for every prime `p ∤ N` and every `n`, where `c (n / p)` is
read as `0` when `p ∤ n` (`IsHeckeRec a b N c`), as the `q`-coefficients of an eigenvector of the
Hecke operators `T_p`, `p ∤ N`, do, with `b p = ε(p) p^{k-1}`. If `c n₀ ≠ 0` for some `n₀ ≠ 0`,
there is `m ≠ 0`, all of whose prime factors divide `N`, with `c m ≠ 0` and `c (m n) = c m · Λ(n)`
for every `n ≠ 0` prime to `N`, where `Λ = heckeMult a b` is multiplicative with
`Λ(p ^ r) = h_r` for every prime `p`, the sequence `h_0 = 1`, `h_1 = a p`,
`h_{r+2} = a p · h_{r+1} - b p · h_r` (`heckeSeq`, `heckeMult_prime_pow`).

This is the first step of the argument of the remark on Deligne–Serre's Proposition 5.1 that does
not pass through primitive forms; for `p ∤ N` the recurrence is (1.6.1) of Deligne–Serre.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, (1.6.1), p. 509, and Proposition 5.1, p. 518. -/
theorem exists_mul_eq_mul_heckeMult {N : ℕ} {c : ℕ → R} (hc : IsHeckeRec a b N c) {n₀ : ℕ}
    (hn₀ : n₀ ≠ 0) (hc₀ : c n₀ ≠ 0) :
    ∃ m : ℕ, m ≠ 0 ∧ c m ≠ 0 ∧ (∀ p : ℕ, p.Prime → p ∣ m → p ∣ N) ∧
      ∀ n : ℕ, n ≠ 0 → n.Coprime N → c (m * n) = c m * heckeMult a b n := by
  obtain ⟨m, n', rfl, hm, hn'⟩ := exists_mul_coprime (N := N) hn₀
  have hall : ∀ n : ℕ, n ≠ 0 → n.Coprime N → c (m * n) = c m * heckeMult a b n :=
    fun n hn hnN ↦ mul_eq_mul_heckeMult hc m n hn hnN (coprime_of_coprime hm hnN)
  refine ⟨m, left_ne_zero_of_mul hn₀, fun h ↦ hc₀ ?_, hm, hall⟩
  rw [hall n' (right_ne_zero_of_mul hn₀) hn', h, zero_mul]

end MetaMathlibExt.HeckeMultiplicative
