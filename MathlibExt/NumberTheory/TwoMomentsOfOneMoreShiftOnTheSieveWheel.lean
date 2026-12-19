/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Adding one offset to three shifts on a finite sieve wheel -/

namespace MetaMathlibExt
open Finset
private def H : Finset ℕ :=
  {0, 2, 6}

private def base :=
  (range 210).filter fun n ↦ ∀ h ∈ H, (n + h).Coprime 210

private def A (t : ℕ) :=
  (base.filter fun n ↦ (n + t).Coprime 210).card

private def exactCount (t : ℕ) :=
  ((range 210).filter fun n ↦ ∀ h ∈ insert t H, (n + h).Coprime 210).card

private theorem link (t : ℕ) : exactCount t = A t := by
  unfold exactCount A base; congr 1
  ext n; simp only [mem_filter, forall_mem_insert]; tauto

private def primes : Finset ℕ :=
  { 2, 3, 5, 7 }

private def res (p : ℕ) :=
  H.image (fun h ↦ h % p)

private def fac (p t : ℕ) :=
  p - (res p).card - (if t % p ∈ res p then 0 else 1)

private def moment (k : ℕ) :=
  ∏ p ∈ primes,
    ((res p).card * (p - (res p).card) ^ k + (p - (res p).card) * (p - (res p).card - 1) ^ k)

private theorem crt : ∀ t ∈ range 210, A t = ∏ p ∈ primes, fac p t := by decide +kernel

private theorem counts :
    ∀ i : Fin 5,
      ((range 210).filter fun t ↦ A t = ![0, 3, 4, 6, 8] i).card = ![140, 16, 12, 24, 18] i :=
  by decide +kernel

private theorem moments :
    (∑ t ∈ range 210, A t) = 384 ∧
      (∑ t ∈ range 210, (A t) ^ 2) = 2352 ∧ moment 1 = 384 ∧ moment 2 = 2352 :=
  by decide +kernel

private theorem rest :
    base.card = 8 ∧
      (range 210).image A = {0, 3, 4, 6, 8} ∧
        (res 2).card = 1 ∧ (res 3).card = 2 ∧ (res 5).card = 3 ∧ (res 7).card = 3 :=
  by decide +kernel

private theorem variance :
    let m : ℚ := (∑ t ∈ range 210, (A t : ℚ)) / 210
    m = 64 / 35 ∧ (∑ t ∈ range 210, ((A t : ℚ) - m) ^ 2) / 210 = 9624 / 1225 := by
  intro m; have e : (∑ t ∈ range 210, (A t : ℚ)) = 384 := by exact_mod_cast moments.1
  have s : (∑ t ∈ range 210, (A t : ℚ) ^ 2) = 2352 := by exact_mod_cast moments.2.1
  have v : m = 64 / 35 := by dsimp only [m]; rw [e]; norm_num
  refine ⟨v, ?_⟩;
  have eq (t : ℕ) : ((A t : ℚ) - m) ^ 2 = (A t : ℚ) ^ 2 - 2 * m * A t + m ^ 2 := by ring
  simp_rw [eq];
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, e, s, sum_const, card_range, nsmul_eq_mul,
    v];
  norm_num

/-- **Two moments of one more shift on the sieve wheel**

Let $W=210$, $H=\{0,2,6\}$ and $A(t)=\#\{0\le n<W:\gcd(n+h,W)=1$ for every
$h\in H\cup\{t\}\}$. Eight starts avoid the primes of $W$ at every offset of $H$.
At $p=2,3,5,7$, $H$ occupies $\nu_p=1,2,3,3$ residue classes respectively. For
$0\le t<210$, $A(t)=\prod_{p\mid W}(p-\nu_p-[t\bmod p\notin H\bmod p])$.
The values $0,3,4,6,8$ occur $140,16,12,24,18$ times. For $k=1,2$ the sums
$\sum_t A(t)^k$ are $384,2352$, also given by
$\prod_{p\mid W}(\nu_p(p-\nu_p)^k+(p-\nu_p)(p-\nu_p-1)^k)$.
For a uniform residue $t$, the mean is $64/35$ and the variance is $9624/1225$.

Source: K. Soundararajan, [Small gaps between prime numbers: The work of Goldston–Pintz–Yıldırım](https://arxiv.org/pdf/math/0605696#page=8),
pp. 7–9, the local factors (2) and averaging over shifts. Only a single finite period is used. -/
public theorem two_moments_of_one_more_shift_on_the_sieve_wheel :
    let H : Finset ℕ := {0, 2, 6};
    let ps : Finset ℕ := { 2, 3, 5, 7 }
    let R (p : ℕ) := H.image (fun h ↦ h % p)
    let A (t : ℕ) := ((range 210).filter fun n ↦ ∀ h ∈ insert t H, (n + h).Coprime 210).card
    let M (k : ℕ) :=
      ∏ p ∈ ps,
        ((R p).card * (p - (R p).card) ^ k + (p - (R p).card) * (p - (R p).card - 1) ^ k)
    let m : ℚ := (∑ t ∈ range 210, (A t : ℚ)) / 210
    ((range 210).filter fun n ↦ ∀ h ∈ H, (n + h).Coprime 210).card = 8 ∧
      ((R 2).card, (R 3).card, (R 5).card, (R 7).card) = (1, 2, 3, 3) ∧
        (∀ t ∈ range 210, A t = ∏ p ∈ ps, (p - (R p).card - (if t % p ∈ R p then 0 else 1))) ∧
          (range 210).image A = {0, 3, 4, 6, 8} ∧
            (∀ i : Fin 5,
                ((range 210).filter fun t ↦ A t = ![0, 3, 4, 6, 8] i).card =
                  ![140, 16, 12, 24, 18] i) ∧
              (∑ t ∈ range 210, A t) = 384 ∧
                (∑ t ∈ range 210, (A t) ^ 2) = 2352 ∧
                  M 1 = 384 ∧
                    M 2 = 2352 ∧
                      m = 64 / 35 ∧
                        (∑ t ∈ range 210, ((A t : ℚ) - m) ^ 2) / 210 = 9624 / 1225 := by
  intro h ps r a m avg; have eq : a = A := funext link
  have ma : avg = (∑ t ∈ range 210, (A t : ℚ)) / 210 := by dsimp only [avg]; rw [eq]
  rw [ma, eq]; obtain ⟨hc, hs, h2, h3, h5, h7⟩ := rest;
  refine
    ⟨hc, ?_, crt, hs, counts, moments.1, moments.2.1, moments.2.2.1, moments.2.2.2, variance⟩
  change ((res 2).card, (res 3).card, (res 5).card, (res 7).card) = _; rw [h2, h3, h5, h7]

end MetaMathlibExt
