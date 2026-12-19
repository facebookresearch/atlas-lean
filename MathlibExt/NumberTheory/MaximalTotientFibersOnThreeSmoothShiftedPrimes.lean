/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Maximal totient fibers on three smooth-shifted primes -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def primes : List ℕ :=
  (List.range' 2 99).filter (fun p ↦ decide (p.Prime ∧ p - 1 ∈ Nat.smoothNumbers 8))

private def triples : List (ℕ × ℕ × ℕ) :=
  primes.flatMap
    (fun p ↦
      primes.flatMap
        (fun q ↦ if p < q then (primes.filter (q < ·)).map (fun r ↦ (p, q, r)) else []))

private def prod3 (u : ℕ × ℕ × ℕ) : ℕ :=
  u.1 * u.2.1 * u.2.2

private def key (u : ℕ × ℕ × ℕ) : ℕ :=
  (u.1 - 1) * (u.2.1 - 1) * (u.2.2 - 1)

private def values : List ℕ :=
  triples.map key

private def fib (t : ℕ) : ℕ :=
  values.count t

private def support : List ℕ :=
  values.eraseDups

private theorem arithmetic :
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 37, 41, 43, 61, 71, 73, 97] ∧
      triples.length = 680 ∧
        (triples.map prod3).Nodup ∧
          support.length = 276 ∧
            (List.range' 1 9).map (fun n ↦ support.countP (fun v ↦ fib v == n)) =
                [122, 49, 40, 29, 16, 6, 8, 2, 4] ∧
              (support.filter (fun v ↦ fib v == 9)).toFinset = { 720, 2880, 4320, 5040 } ∧
                (triples.filter (fun u ↦ key u == 720)) =
                  [(2, 11, 73), (2, 13, 61), (2, 19, 41), (3, 7, 61), (3, 11, 37),
                    (3, 13, 31), (5, 7, 31), (5, 11, 19), (7, 11, 13)] :=
  by repeat' apply And.intro <;> decide +kernel

private theorem ordered :
    (∀ u ∈ triples, u.1.Prime ∧ u.2.1.Prime ∧ u.2.2.Prime ∧ u.1 < u.2.1 ∧ u.2.1 < u.2.2) := by
  decide +kernel

private theorem formula (u : ℕ × ℕ × ℕ) (hu : u ∈ triples) : Nat.totient (prod3 u) = key u := by
  obtain ⟨p, q, r, h, k⟩ := ordered u hu; have pq := (Nat.coprime_primes p q).mpr h.ne;
  have pr := (Nat.coprime_primes p r).mpr (lt_trans h k).ne;
  have qr := (Nat.coprime_primes q r).mpr k.ne
  unfold prod3 key;
  rw [Nat.totient_mul (Nat.coprime_mul_iff_left.mpr ⟨pr, qr⟩), Nat.totient_mul pq,
    Nat.totient_prime p, Nat.totient_prime q, Nat.totient_prime r]

private theorem census :
    (∀ u ∈ triples, Nat.totient (prod3 u) = key u) ∧
      (∀ t : ℕ,
        (triples.map (fun u ↦ Nat.totient (prod3 u))).count t ≤ 9 ∧
          ((triples.map (fun u ↦ Nat.totient (prod3 u))).count t = 9 ↔
            t ∈ ({ 720, 2880, 4320, 5040 } : Finset ℕ))) := by
  refine ⟨formula, ?_⟩; intro t;
  have e : triples.map (fun u ↦ Nat.totient (prod3 u)) = values := List.map_congr_left formula
  rw [e]; change fib t ≤ 9 ∧ _; by_cases h : t ∈ support
  · exact
      (by decide +kernel :
          ∀ t ∈ support, fib t ≤ 9 ∧ (fib t = 9 ↔ t ∈ ({ 720, 2880, 4320, 5040 } : Finset ℕ)))
        t h
  · have m : t ∉ values := fun ht ↦ h (List.mem_eraseDups.mpr ht);
    have z : fib t = 0 := List.count_eq_zero.mpr m
    have ss : ∀ t ∈ ({ 720, 2880, 4320, 5040 } : Finset ℕ), t ∈ support := by decide +kernel
    change fib t ≤ 9 ∧ (fib t = 9 ↔ _); rw [z];
    exact ⟨by decide, ⟨fun q ↦ (by omega), fun k ↦ (h (ss t k)).elim⟩⟩

/-- **Maximal totient fibers on three smooth-shifted primes**

Take $p < q<r$ among the primes at most 100 such that each predecessor is seven-smooth:
$2,3,5,7,11,13,17,19,29,31,37,41,43,61,71,73,97$. The 680 products $pqr$ are distinct,
and their totients $(p-1)(q-1)(r-1)$ take 276 different values. For multiplicities
$1,2,3,4,5,6,7,8,9$ the numbers of values are $122,49,40,29,16,6,8,2,4$.
Exactly $720,2880,4320,5040$ have nine preimages; none has more than nine in this family.
For 720 the prime factors are $(2,11,73),(2,13,61),(2,19,41),(3,7,61),(3,11,37),$
$(3,13,31),(5,7,31),(5,11,19),(7,11,13)$.

Source: Andrew Granville, [Smooth numbers: computational number theory and beyond](https://dms.umontreal.ca/~andrew/PDF/msrire.pdf#page=38),
MSRI Publications 44 (2008), §5.3, p. 304, the construction by products of primes with
smooth predecessors. The complete finite distribution is derived here. -/
public theorem maximal_totient_fibers_on_three_smooth_shifted_primes :
    let primes : List ℕ :=
      (List.range' 2 99).filter (fun p ↦ decide (p.Prime ∧ p - 1 ∈ Nat.smoothNumbers 8))
    let triples : List (ℕ × ℕ × ℕ) :=
      primes.flatMap
        (fun p ↦
          primes.flatMap
            (fun q ↦ if p < q then (primes.filter (q < ·)).map (fun r ↦ (p, q, r)) else []))
    let prod3 (u : ℕ × ℕ × ℕ) : ℕ := u.1 * u.2.1 * u.2.2
    let key (u : ℕ × ℕ × ℕ) : ℕ := (u.1 - 1) * (u.2.1 - 1) * (u.2.2 - 1)
    let values : List ℕ := triples.map key
    let fib (t : ℕ) : ℕ := values.count t
    let support : List ℕ := values.eraseDups
    (primes = [2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 37, 41, 43, 61, 71, 73, 97] ∧
        triples.length = 680 ∧
          (triples.map prod3).Nodup ∧
            support.length = 276 ∧
              (List.range' 1 9).map (fun n ↦ support.countP (fun v ↦ fib v == n)) =
                  [122, 49, 40, 29, 16, 6, 8, 2, 4] ∧
                (support.filter (fun v ↦ fib v == 9)).toFinset = { 720, 2880, 4320, 5040 } ∧
                  (triples.filter (fun u ↦ key u == 720)) =
                    [(2, 11, 73), (2, 13, 61), (2, 19, 41), (3, 7, 61), (3, 11, 37),
                      (3, 13, 31), (5, 7, 31), (5, 11, 19), (7, 11, 13)]) ∧
      (∀ u ∈ triples, Nat.totient (prod3 u) = key u) ∧
        (∀ t : ℕ,
          (triples.map (fun u ↦ Nat.totient (prod3 u))).count t ≤ 9 ∧
            ((triples.map (fun u ↦ Nat.totient (prod3 u))).count t = 9 ↔
              t ∈ ({ 720, 2880, 4320, 5040 } : Finset ℕ))) := by
  intro primes triples prod3 key values fib support
  exact ⟨arithmetic, census⟩

end MetaMathlibExt
