/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.CarmichaelNumber
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Three-prime Carmichael numbers with least prime thirteen -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def pairs : List (ℕ × ℕ) :=
  [(37, 61), (37, 97), (37, 241), (61, 397), (97, 421)]

private def certs : List (ℕ × ℕ × ℕ) :=
  [(2445, 815, 489), (3888, 1296, 486), (9660, 3220, 483), (26235, 5247, 795),
    (44240, 5530, 1264)]

private theorem dropFactor {d t : ℕ} (hd : 1 < d) (ht : 0 < t) (h : d - 1 ∣ t * d - 1) :
    d - 1 ∣ t - 1 := by
  have eq : t * d - 1 = (t - 1) + (d - 1) * t := by
    have z := Nat.sub_add_cancel (by
    omega : 1 ≤ d)
    have w := Nat.sub_add_cancel (by
    omega : 1 ≤ t)
    have hpos : 0 < t * d := Nat.mul_pos ht (by omega)
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ t * d), congrArg (· * t) z]
  rw [eq] at h; exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr h

private theorem reduce {q r : ℕ} (l : 13 < q) (u : q < r) (qp : q.Prime) (rp : r.Prime)
    (h : (13 * q * r).IsCarmichael) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 12 ∧ q ≤ 301 ∧ r ≤ 13 * q ∧ k * (r - 1) = 13 * q - 1 := by
  obtain ⟨_, _, _, test⟩ := Nat.isCarmichael_iff_korselt.mp h
  have v := test r rp (dvd_mul_left r (13 * q));
  have w := test q qp (dvd_mul_of_dvd_left (dvd_mul_left q 13) r);
  rw [show 13 * q * r = (13 * r) * q by ring] at w
  have qpos := qp.pos; have rpos := rp.pos
  have a := dropFactor (by
  omega) (by positivity) v
  have b := dropFactor (by omega) (by positivity) w
  obtain ⟨k, hk⟩ := a; have e : k * (r - 1) = 13 * q - 1 := by rw [mul_comm, ← hk]
  have ek : 0 < k := by by_contra! h0; rw [show k = 0 by omega, zero_mul] at e; omega
  have kl : k ≤ 12 := by
    by_contra! H; have w := Nat.mul_le_mul_right (r - 1) H; rw [e] at w
    omega
  have rbound : r ≤ 13 * q := by have z := Nat.le_mul_of_pos_left (r - 1) ek; omega
  have j : (q - 1) ∣ 12 * (13 + k) := by
    have m := dvd_mul_of_dvd_right b k; have z : (q - 1) ∣ 169 * (q - 1) := dvd_mul_left _ _
    have e2 : k * (13 * r - 1) = 12 * (13 + k) + 169 * (q - 1) := by
      have pos : 1 ≤ 13 * r := by omega
      nlinarith [Nat.sub_add_cancel pos, Nat.sub_add_cancel (show 1 ≤ r by omega),
        Nat.sub_add_cancel (show 1 ≤ q by omega),
        Nat.sub_add_cancel (show 1 ≤ 13 * q by omega),
        congrArg (k * ·) (Nat.sub_add_cancel pos),
        congrArg (k * ·) (Nat.sub_add_cancel (show 1 ≤ r by omega))]
    exact (Nat.dvd_add_iff_left z).mpr (e2 ▸ m)
  have small := Nat.le_of_dvd (by positivity) j; exact ⟨k, ek, kl, by omega, rbound, e⟩

private def test (q k : ℕ) : Bool :=
  let r : ℕ := (13 * q - 1) / k + 1;
  decide
    ((0 < k ∧
        13 < q ∧
          q < r ∧
            q.Prime ∧
              r.Prime ∧
                12 ∣ 13 * q * r - 1 ∧ q - 1 ∣ 13 * q * r - 1 ∧ r - 1 ∣ 13 * q * r - 1) →
      (q, r) ∈ pairs)

private theorem scanned : ∀ q : Fin 302, ∀ k : Fin 13, test q k = true := by decide +kernel

private theorem search :
    ∀ q : Fin 302,
      ∀ k : Fin 13,
        let r : ℕ := (13 * q.val - 1) / k.val + 1;
        0 < k.val →
          13 < q.val →
            q.val < r →
              q.val.Prime →
                r.Prime →
                  12 ∣ 13 * q.val * r - 1 →
                    q.val - 1 ∣ 13 * q.val * r - 1 →
                      r - 1 ∣ 13 * q.val * r - 1 → (q.val, r) ∈ pairs := by
  intro q k r a b c d e f g h
  exact of_decide_eq_true (scanned q k) ⟨a, b, c, d, e, f, g, h⟩

private theorem certify : ∀ z ∈ pairs, (13 * z.1 * z.2).IsCarmichael := by
  intro z hz; obtain ⟨q, r⟩ := z
  have allok :
    ∀ w ∈ pairs,
      let i := w.1;
      let j := w.2;
      let n := 13 * i * j;
      13 < i ∧ i < j ∧ i.Prime ∧ j.Prime ∧ 12 ∣ n - 1 ∧ i - 1 ∣ n - 1 ∧ j - 1 ∣ n - 1 :=
    by dsimp only; decide +kernel
  obtain ⟨l, u, hq, hr, da, db, dc⟩ := allok (q, r) hz; dsimp only at l u hq hr da db dc ⊢
  have hp : Nat.Prime 13 := by decide
  have pq := (Nat.coprime_primes hp hq).mpr l.ne;
  have qr := (Nat.coprime_primes hq hr).mpr u.ne;
  have pr := (Nat.coprime_primes hp hr).mpr (l.trans u).ne
  apply Nat.isCarmichael_iff_korselt.mpr;
  refine ⟨by nlinarith, Nat.not_prime_mul (by omega) hr.ne_one, ?_, ?_⟩
  · rw [Nat.squarefree_mul (Nat.coprime_mul_iff_left.mpr ⟨pr, qr⟩), Nat.squarefree_mul pq];
    exact
      ⟨⟨(Nat.prime_iff.mp hp).squarefree, (Nat.prime_iff.mp hq).squarefree⟩,
        (Nat.prime_iff.mp hr).squarefree⟩
  · intro t ht d; rw [ht.dvd_mul, ht.dvd_mul] at d; rcases d with (d | d) | d
    · rwa [(Nat.prime_dvd_prime_iff_eq ht hp).mp d]
    · rwa [(Nat.prime_dvd_prime_iff_eq ht hq).mp d]
    · rwa [(Nat.prime_dvd_prime_iff_eq ht hr).mp d]

private theorem classify (q r : ℕ) (l : 13 < q) (u : q < r) (qp : q.Prime) (rp : r.Prime) :
    ((13 * q * r).IsCarmichael → q ≤ 301 ∧ r ≤ 13 * q) ∧
      ((13 * q * r).IsCarmichael ↔ (q, r) ∈ pairs) := by
  constructor
  · intro h; obtain ⟨_, _, _, a, b, _⟩ := reduce l u qp rp h; exact ⟨a, b⟩
  · constructor
    · intro h; obtain ⟨k, kp, ku, qu, _, e⟩ := reduce l u qp rp h;
      have eq : (13 * q - 1) / k + 1 = r := by rw [← e, Nat.mul_div_cancel_left _ kp]; omega
      have T := (Nat.isCarmichael_iff_korselt.mp h).2.2.2;
      have m := search ⟨q, by omega⟩ ⟨k, by omega⟩;
      change 0 < k → 13 < q → q < (13 * q - 1) / k + 1 → _ at m; rw [eq] at m;
      exact
        m kp l u qp rp
          (T _ (by decide : Nat.Prime 13) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
          (T _ qp (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)) (T _ rp (dvd_mul_left _ _))
    · exact certify (q, r)

/-- **Three-prime Carmichael numbers with least prime thirteen**

For primes $13<q<r$, the product $13qr$ is a Carmichael number exactly at
$(q,r)=(37,61),(37,97),(37,241),(61,397),(97,421)$, giving the five numbers
$29341,46657,115921,314821,530881$. Indeed $k=(13q-1)/(r-1)$ is integral with
$1\le k\le12$. Since $q-1\mid13r-1$, one has $q-1\mid12(13+k)$, whence $q\le301$
and $r\le13q$. These bounds follow from Korselt’s conditions and are not search assumptions.
For the five products the quotients by $12,q-1,r-1$ of $13qr-1$ are respectively
$(2445,815,489),(3888,1296,486),(9660,3220,483),(26235,5247,795),(44240,5530,1264)$.

Source: Carl Pomerance, [A note on Carmichael numbers in residue classes](https://math.dartmouth.edu/~carlp/carmapIntegers.pdf#page=2),
§2, pp. 2–3, Korselt’s criterion. The bound and classification are derived here. -/
public theorem three_prime_carmichael_numbers_with_least_prime_thirteen :
    let pairs : List (ℕ × ℕ) := [(37, 61), (37, 97), (37, 241), (61, 397), (97, 421)]
    let certs : List (ℕ × ℕ × ℕ) :=
      [(2445, 815, 489), (3888, 1296, 486), (9660, 3220, 483), (26235, 5247, 795),
        (44240, 5530, 1264)]
    (∀ q r : ℕ,
        13 < q →
          q < r →
            q.Prime →
              r.Prime →
                ((13 * q * r).IsCarmichael → q ≤ 301 ∧ r ≤ 13 * q) ∧
                  ((13 * q * r).IsCarmichael ↔ (q, r) ∈ pairs)) ∧
      (pairs.map (fun (q, r) ↦ 13 * q * r)) = [29341, 46657, 115921, 314821, 530881] ∧
        (pairs.map
            (fun (q, r) ↦
              let n := 13 * q * r - 1;
              (n / 12, n / (q - 1), n / (r - 1)))) =
          certs := by
  intro pairs certs
  exact ⟨classify, by decide, by decide⟩

end MetaMathlibExt
