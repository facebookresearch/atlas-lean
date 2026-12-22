/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.CarmichaelNumber
import Mathlib.Tactic

/-! # Three-prime Carmichael numbers with a small least factor -/

namespace MetaMathlibExt
namespace SmallLeastCarmichael
private lemma other (s m : ℕ) (S : 0 < s) (M : 0 < m) (D : s - 1 ∣ s * m - 1) :
    s - 1 ∣ m - 1 := by
  have E : (s - 1) * m + (m - 1) = s * m - 1 := by zify [S, M, Nat.mul_pos S M]; ring
  rw [← E] at D; exact (Nat.dvd_add_right (dvd_mul_right (s - 1) m)).mp D

private lemma reduction {p q r : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime) (pq : p < q)
    (qr : q < r) (C : (p * q * r).IsCarmichael) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ k * (r - 1) = p * q - 1 ∧ q - 1 ∣ (p - 1) * (p + k) := by
  have D := C.prime_sub_one_dvd R (dvd_mul_left ..); rw [mul_comm (p * q) r] at D
  obtain ⟨k, E⟩ := other r (p * q) R.pos (Nat.mul_pos P.pos Q.pos) D
  have T : k * (r - 1) = p * q - 1 := by rw [mul_comm, E]
  have K : 0 < k := by
    by_contra! H; have O := P.two_le; have O' := Q.two_le; have Z : k = 0 := by omega
    have B := Nat.mul_le_mul O O'; rw [Z, zero_mul] at T; omega
  have K' : k < p := by
    by_contra! H; have V := Nat.mul_le_mul H (show q ≤ r - 1 by omega);
    have U := Nat.mul_pos P.pos Q.pos; omega
  refine ⟨k, K, K', T, ?_⟩
  have d := C.prime_sub_one_dvd Q (dvd_mul_of_dvd_left (dvd_mul_left q p) r)
  have d' : q - 1 ∣ p * r - 1 :=
    other q (p * r) Q.pos (Nat.mul_pos P.pos R.pos)
      (by simpa [mul_comm, mul_left_comm, mul_assoc] using d)
  let Z := ZMod (q - 1); have zero : ((q - 1 : ℕ) : Z) = 0 := ZMod.natCast_self _;
  have one : (q : Z) = 1 := by
    rw [Nat.cast_sub Q.one_le, Nat.cast_one, sub_eq_zero] at zero;
    exact zero
  have pr : (p : Z) * r = 1 := by
    have z : ((p * r - 1 : ℕ) : Z) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr d';
    rw [Nat.cast_sub (Nat.mul_pos P.pos R.pos), Nat.cast_mul, Nat.cast_one, sub_eq_zero] at z;
    exact z
  have e : (k : Z) * (r - 1) = p - 1 := by
    simpa only [Nat.cast_mul, Nat.cast_sub R.one_le, Nat.cast_sub (Nat.mul_pos P.pos Q.pos),
      Nat.cast_one, one, mul_one] using congrArg (fun x : ℕ ↦ (x : Z)) T
  apply (ZMod.natCast_eq_zero_iff ..).mp; change (((p - 1) * (p + k) : ℕ) : Z) = 0;
  rw [Nat.cast_mul, Nat.cast_sub P.one_le, Nat.cast_add, Nat.cast_one];
  linear_combination (k : Z) * pr - (p : Z) * e

private def target (p n : ℕ) : Prop :=
  (p = 3 ∧ n = 561) ∨
    (p = 5 ∧ n ∈ ([1105, 2465, 10585] : List ℕ)) ∨
      (p = 7 ∧ n ∈ ([1729, 2821, 6601, 8911, 15841, 52633] : List ℕ))

private instance decTarget (p n : ℕ) : Decidable (target p n) := by
  unfold target;
  infer_instance

private lemma cert :
    ∀ p : Fin 8,
      ∀ q : Fin 80,
        ∀ k : Fin 7,
          let r : ℕ := (p.val * q.val - 1) / k.val + 1;
          let n := p.val * q.val * r;
          p.val.Prime →
            q.val.Prime →
              r.Prime →
                p.val < q.val →
                  q.val < r →
                    0 < k.val →
                      k.val < p.val →
                        k.val * (r - 1) = p.val * q.val - 1 →
                          q.val - 1 ∣ (p.val - 1) * (p.val + k.val) →
                            p.val - 1 ∣ n - 1 → q.val - 1 ∣ n - 1 → target p.val n :=
  by decide +kernel

end SmallLeastCarmichael
open SmallLeastCarmichael

/-- **A finite divisor test for the remaining primes of a three-prime Carmichael number.**

Let $p<q<r$ be primes and suppose $pqr$ is Carmichael. Then
$k=(pq-1)/(r-1)$ is a positive integer less than $p$, and $q-1$ divides $(p-1)(p+k)$.
Thus fixing the least prime bounds the search for the other two, without bounding $pqr$
in advance.

Source: Keith Conrad, [Carmichael Numbers and Korselt’s Criterion](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/carmichaelkorselt.pdf#page=3),
Theorem 5(iii), reduces the Korselt divisibility to the complementary factor. The bound
and the divisor test follow by applying that reduction to two primes. -/
public theorem divisor_test_three_prime_carmichael {p q r : ℕ} (P : p.Prime) (Q : q.Prime)
    (R : r.Prime) (pq : p < q) (qr : q < r) (C : (p * q * r).IsCarmichael) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ k * (r - 1) = p * q - 1 ∧ q - 1 ∣ (p - 1) * (p + k) :=
  reduction P Q R pq qr C

/-- **Three-prime Carmichael numbers with least prime at most seven.**

Suppose $p<q<r$ are primes and $p\leq7$. For $p=3$ the only Carmichael product is 561;
for $p=5$ the products are 1105, 2465 and 10585; for $p=7$ they are 1729, 2821, 6601,
8911, 15841 and 52633. No even product works. There is no assumed upper bound on $r$.

Source: Keith Conrad, [Carmichael Numbers and Korselt’s Criterion](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/carmichaelkorselt.pdf),
pp. 1–3, gives the first examples and Korselt’s criterion. The exhaustive classification
by least prime follows from the finite divisor test. -/
public theorem three_prime_carmichael_least_prime_at_most_seven {p q r : ℕ} (P : p.Prime)
    (Q : q.Prime) (R : r.Prime) (pq : p < q) (qr : q < r) (hp : p ≤ 7) :
    let n := p * q * r;
    n.IsCarmichael ↔
      (p = 3 ∧ n = 561) ∨
        (p = 5 ∧ n ∈ ([1105, 2465, 10585] : List ℕ)) ∨
          (p = 7 ∧ n ∈ ([1729, 2821, 6601, 8911, 15841, 52633] : List ℕ)) := by
  dsimp only; constructor
  · intro C; obtain ⟨k, K, L, E, D⟩ := reduction P Q R pq qr C
    have T : 0 < (p - 1) * (p + k) := Nat.mul_pos (by have := P.two_le; omega) (by omega)
    have B := Nat.le_of_dvd T D;
    have b := Nat.mul_le_mul (show p - 1 ≤ 6 by omega) (show p + k ≤ 13 by omega);
    have qq : q < 80 := by omega
    have eq : (p * q - 1) / k + 1 = r := by
      rw [← E, Nat.mul_div_cancel_left _ K];
      have := R.pos; omega
    have z := cert ⟨p, by omega⟩ ⟨q, qq⟩ ⟨k, by omega⟩; dsimp only at z; rw [eq] at z
    exact
      z P Q R pq qr K L E D (C.prime_sub_one_dvd P (dvd_mul_of_dvd_left (dvd_mul_right ..) _))
        (C.prime_sub_one_dvd Q (dvd_mul_of_dvd_left (dvd_mul_left ..) _))
  · intro h
    have yes (n : ℕ)
      (h : n ∈ ([561, 1105, 2465, 10585, 1729, 2821, 6601, 8911, 15841, 52633] : List ℕ)) :
      n.IsCarmichael := by
      rw [Nat.isCarmichael_iff_korselt_primeFactorsList];
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h;
      rcases h with h | h | h | h | h | h | h | h | h | h <;> subst n <;> simp <;> norm_num
    apply yes; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto

end MetaMathlibExt
