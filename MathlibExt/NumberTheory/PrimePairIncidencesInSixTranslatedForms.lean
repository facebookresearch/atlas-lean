/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GPYMaynardSieveReduction
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Pair incidences among six translated prime tests -/

namespace MetaMathlibExt
open Finset MathlibExt.NumberTheory.GPYMaynard
private def H : Finset ℕ :=
  {0, 4, 6, 10, 12, 16}

private def off : Fin 6 → ℕ :=
  ![0, 4, 6, 10, 12, 16]

private def starts :=
  Ico 1000 2000

private def hits (n : ℕ) :=
  H.filter fun h ↦ (n + h).Prime

private def both (n : ℕ) (ij : Fin 6 × Fin 6) :=
  (n + off ij.1).Prime ∧ (n + off ij.2).Prime

private instance decBoth (n ij) : Decidable (both n ij) := by unfold both; infer_instance

private def pairs :=
  (univ : Finset (Fin 6 × Fin 6)).filter fun ij ↦ ij.1 < ij.2

private def m (i j : Fin 6) :=
  (starts.filter fun n ↦ both n (i, j)).card

private def vals : Fin 6 → Fin 6 → ℕ :=
  ![![135, 24, 55, 34, 53, 21], ![24, 136, 26, 55, 26, 53], ![55, 26, 136, 24, 55, 34],
    ![34, 55, 24, 135, 26, 55], ![53, 26, 55, 26, 136, 23], ![21, 53, 34, 55, 23, 135]]

private theorem localPairs (n : ℕ) :
    (primeShiftCount H n).choose 2 = (pairs.filter (both n)).card := by
  have allS :
    ∀ u ∈ H.powerset,
      u.card.choose 2 = (pairs.filter (fun ij ↦ off ij.1 ∈ u ∧ off ij.2 ∈ u)).card :=
    by decide +kernel
  have eq : ∀ i : Fin 6, off i ∈ H := by decide +kernel
  have h := allS (hits n) (mem_powerset.mpr (filter_subset _ _)); unfold both;
  simpa only [hits, mem_filter, eq, true_and, primeShiftCount] using h

private theorem double :
    (∑ n ∈ starts, (primeShiftCount H n).choose 2) = ∑ v ∈ pairs, m v.1 v.2 := by
  simp only [localPairs, m, card_filter]; exact sum_comm

private def trial : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial.all (fun p ↦ p == n || n % p != 0)

private theorem small_spec {n : ℕ} (bound : n ≤ 2020) : smallPrime n = true ↔ n.Prime := by
  have table : ∀ p : Fin 45, p.val.Prime → p.val ∈ trial := by decide +kernel
  have primeTable : ∀ p ∈ trial, Nat.Prime p := by decide +kernel
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨hn, h⟩; by_contra notPrime
    have sq := Nat.minFac_sq_le_self (by omega : 0 < n) notPrime
    have lt : n.minFac < 45 := by nlinarith
    have prm := Nat.minFac_prime (by omega : n ≠ 1)
    rcases h _ (table ⟨_, lt⟩ prm) with e | e
    · exact notPrime (e ▸ prm)
    · exact e (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))
  · intro h; refine ⟨h.two_le, ?_⟩; intro p hp
    by_cases eq : p ∣ n
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (primeTable p hp) h).mp eq)
    · exact Or.inr (Nat.dvd_iff_mod_eq_zero.not.mp eq)

private def testPrime (n : ℕ) : Bool :=
  if n ≤ 2020 then smallPrime n else decide n.Prime

private theorem test_spec (n : ℕ) : testPrime n = true ↔ n.Prime := by
  unfold testPrime; split <;> rename_i h
  · exact small_spec h
  · simp

private def fastHits (n : ℕ) :=
  (H.filter fun h ↦ testPrime (n + h)).card

private def fBoth (n : ℕ) (i j : Fin 6) :=
  testPrime (n + off i) && testPrime (n + off j)

private theorem eqCount (n : ℕ) : primeShiftCount H n = fastHits n := by
  simp [primeShiftCount, fastHits, test_spec]

private theorem matrix (i j : Fin 6) : m i j = vals i j := by
  have e : m i j = (starts.filter (fun n ↦ fBoth n i j)).card := by
    unfold m fBoth both
    simp only [Bool.and_eq_true, test_spec]
  rw [e];
  exact
    (by decide +kernel : ∀ i j : Fin 6, (starts.filter (fun n ↦ fBoth n i j)).card = vals i j)
      i j

private def hist : Fin 7 → ℕ :=
  ![572, 175, 159, 65, 20, 9, 0]

private def best : Finset ℕ :=
  { 1087, 1291, 1423, 1477, 1483, 1597, 1861, 1867, 1987 }

private theorem freq (k : Fin 7) :
    (starts.filter fun n ↦ primeShiftCount H n = k.val).card = hist k := by
  simp_rw [eqCount]
  exact
    (by decide +kernel :
        ∀ k : Fin 7, (starts.filter fun n ↦ fastHits n = k.val).card = hist k)
      k

private theorem maxHit :
    (∀ n ∈ starts, primeShiftCount H n ≤ 5) ∧
      (starts.filter fun n ↦ primeShiftCount H n = 5) = best :=
  by simp_rw [eqCount]; decide +kernel

private theorem total : (∑ n ∈ starts, (primeShiftCount H n).choose 2) = 564 := by
  rw [double]; simp_rw [matrix]; decide +kernel

/-- **Prime-pair incidences in six translated forms**

At each integer $1000\le n<2000$ count the primes $n+h$ for $h\in H=\{0,4,6,10,12,16\}$.
The counts of starts with $0,1,2,3,4,5,6$ primes are $572,175,159,65,20,9,0$.
The five-prime starts are $1087,1291,1423,1477,1483,1597,1861,1867,1987$.
Write $h_i$ for the offsets in increasing order and $M_{ij}=\sum_n[n+h_i,n+h_j\text{ prime}]$.
For $i<j$ the entries, ordered first by $i$ then by $j$, are
$24,55,34,53,21;\ 26,55,26,53;\ 24,55,34;\ 26,55;\ 23$. The diagonal is
$135,136,136,135,136,135$, and $M_{ji}=M_{ij}$. If $v(n)$ is the number of prime
translates, then $\sum_{i<j}M_{ij}=\sum_n\binom{v(n)}2=564$. The prime partners need
not be consecutive, and $n+h$ need not stay inside the interval for starts.

Source: K. Soundararajan, [Small gaps between prime numbers: The work of Goldston–Pintz–Yıldırım](https://arxiv.org/pdf/math/0605696#page=14),
p. 14, the six offsets immediately before (13), shifted by $-7$. The finite incidence
counts are computed directly. -/
public theorem prime_pair_incidences_in_six_translated_forms :
    let H : Finset ℕ := {0, 4, 6, 10, 12, 16}
    let h : Fin 6 → ℕ := ![0, 4, 6, 10, 12, 16]
    let s := Ico 1000 2000
    let v := primeShiftCount H
    let u : Finset (Fin 6 × Fin 6) := univ.filter (fun ij ↦ ij.1 < ij.2)
    let M (i j : Fin 6) := (s.filter (fun n ↦ (n + h i).Prime ∧ (n + h j).Prime)).card
    (∀ n : ℕ,
        (v n).choose 2 = (u.filter fun ij ↦ (n + h ij.1).Prime ∧ (n + h ij.2).Prime).card) ∧
      (∀ k : Fin 7, (s.filter fun n ↦ v n = k.val).card = ![572, 175, 159, 65, 20, 9, 0] k) ∧
        (∀ n ∈ s, v n ≤ 5) ∧
          (s.filter fun n ↦ v n = 5) =
              { 1087, 1291, 1423, 1477, 1483, 1597, 1861, 1867, 1987 } ∧
            (∀ i j : Fin 6,
                M i j =
                  (![![135, 24, 55, 34, 53, 21], ![24, 136, 26, 55, 26, 53],
                        ![55, 26, 136, 24, 55, 34], ![34, 55, 24, 135, 26, 55],
                        ![53, 26, 55, 26, 136, 23], ![21, 53, 34, 55, 23, 135]] :
                      Fin 6 → Fin 6 → ℕ)
                    i j) ∧
              (∑ n ∈ s, (v n).choose 2) = ∑ ij ∈ u, M ij.1 ij.2 ∧
                (∑ n ∈ s, (v n).choose 2) = 564 :=
  by intro h0 h s v u m; exact ⟨localPairs, freq, maxHit.1, maxHit.2, matrix, double, total⟩

end MetaMathlibExt
