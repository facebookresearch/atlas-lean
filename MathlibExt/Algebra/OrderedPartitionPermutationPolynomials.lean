/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.FieldTheory.Finite.OrderedPartitionCongruence

/-!
# Vishwakarma–Singh congruence for ordered partitions into multiples

`MetaMathlibExt.prime_dvd_sum_compositions_mul_prod_pow` proves that the sum of the weighted
ordered partitions with entries in multiples of `a` and total divisible by `p - 1` vanishes
modulo `p` in the stated range.

Writing each entry as `a` times an entry of `{1, …, k}` exhibits this sum as `a ^ (s * t)`
times the sum of `MetaMathlibExt.prime_dvd_sum_compositions_prod_pow`, from which the
congruence follows.

## References

* Chandan Kumar Vishwakarma and Rajesh P. Singh, *A Congruence Identity on Ordered Partitions
  Using Permutation Polynomials*, INTEGERS 24 (2024), Article A12, Corollary 4.
-/

namespace MetaMathlibExt

open Finset

/-- **Vishwakarma–Singh congruence for ordered partitions into multiples.** Let $p$ be an odd
prime and let $a, k, s, t$ be positive integers with $\gcd(a, p - 1) = 1$, $s \le p - 2$ and
$k \equiv 1 \pmod{p(p-1)}$, such that $p^2 \mid k - 1$ whenever $p - 1 \mid t$. Let
$\mu = \lfloor aks/(p - 1) \rfloor$. Then

$$\sum_{j=1}^{\mu} \sum_{\omega} (\omega_1 \cdots \omega_s)^t \equiv 0 \pmod{p},$$

where for each $j$ the inner sum runs over all $s$-tuples $\omega = (\omega_1, \dots, \omega_s)$
with entries in $\{an : 1 \le n \le k\}$ and $\omega_1 + \cdots + \omega_s = j(p - 1)$.

The source states this with two differences. It assumes $s \not\equiv 0 \pmod{p}$ in place of
$s \le p - 2$; with that hypothesis the claim fails, e.g. for $a = 1$, $p = 3$, $k = 7$, $s = 2$,
$t = 1$. It takes $\mu = \lfloor ks/(p - 1) \rfloor$; with that bound the claim fails for $a > 1$,
e.g. for $p = 5$, $a = 3$, $k = 21$, $s = t = 1$ the sum is $12$. The bound
$\lfloor aks/(p - 1) \rfloor$ covers every multiple of $p - 1$ up to $aks$, the degree of the
$s$-th power of $\sum_{n=1}^{k} (an)^t X^{an}$, to which the proof applies Hermite's criterion.

Source: Chandan Kumar Vishwakarma and Rajesh P. Singh, *A Congruence Identity on Ordered
Partitions Using Permutation Polynomials*, INTEGERS 24 (2024), Article A12, Corollary 4
(`integers-2024-A12-cor-4`). -/
public theorem prime_dvd_sum_compositions_mul_prod_pow {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {a k s t : ℕ} (ha : 0 < a) (hap : a.Coprime (p - 1)) (hk : 0 < k) (hs : 0 < s)
    (hsp : s ≤ p - 2) (ht : 0 < t) (hkcong : k ≡ 1 [MOD p * (p - 1)])
    (hcases : (p - 1) ∣ t → p ^ 2 ∣ k - 1) :
    p ∣ ∑ j ∈ Finset.Icc 1 (a * k * s / (p - 1)),
      ∑ ω ∈ (Fintype.piFinset fun _ : Fin s => (Finset.Icc 1 k).image (a * ·)).filter
          (fun ω => ∑ i, ω i = j * (p - 1)),
        (∏ i, ω i) ^ t := by
  classical
  have hbase := prime_dvd_sum_compositions_prod_pow hp hp2 hk hs hsp ht hkcong hcases
  have hdiv : a * k * s / (p - 1) / a = k * s / (p - 1) := by
    rw [Nat.div_div_eq_div_mul, mul_assoc a k s, mul_comm (p - 1) a,
      Nat.mul_div_mul_left _ _ ha]
  have hinner : ∀ j : ℕ, (∑ ω ∈ (Fintype.piFinset fun _ : Fin s =>
      (Finset.Icc 1 k).image (a * ·)).filter (fun ω => ∑ i, ω i = j * (p - 1)),
      (∏ i, ω i) ^ t)
      = a ^ (s * t) * (if a ∣ j then (∑ ν ∈ (Fintype.piFinset fun _ : Fin s =>
        Finset.Icc 1 k).filter (fun ν => ∑ i, ν i = (j / a) * (p - 1)),
        (∏ i, ν i) ^ t) else 0) := by
    intro j
    have hreindex : (∑ ω ∈ (Fintype.piFinset fun _ : Fin s =>
        (Finset.Icc 1 k).image (a * ·)).filter (fun ω => ∑ i, ω i = j * (p - 1)),
        (∏ i, ω i) ^ t)
        = ∑ ν ∈ (Fintype.piFinset fun _ : Fin s => Finset.Icc 1 k).filter
          (fun ν => a * ∑ i, ν i = j * (p - 1)),
          a ^ (s * t) * (∏ i, ν i) ^ t := by
      symm
      refine Finset.sum_bij (fun ν _ => fun i => a * ν i) ?_ ?_ ?_ ?_
      · intro ν hν
        simp only [Finset.mem_filter, Fintype.mem_piFinset] at hν ⊢
        refine ⟨fun i => Finset.mem_image_of_mem (a * ·) (hν.1 i), ?_⟩
        rw [← Finset.mul_sum]
        exact hν.2
      · intro ν₁ _ ν₂ _ h
        exact funext fun i => mul_left_cancel₀ (ne_of_gt ha) (congrFun h i)
      · intro ω hω
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_image] at hω
        choose n hnmem hneq using hω.1
        refine ⟨fun i => n i, ?_, ?_⟩
        · simp only [Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨hnmem, ?_⟩
          have hsum : (∑ i, ω i) = a * ∑ i, n i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => (hneq i).symm
          exact hsum.symm.trans hω.2
        · exact funext hneq
      · intro ν _
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, mul_pow, ← pow_mul]
    rw [hreindex, ← Finset.mul_sum]
    congr 1
    by_cases haj : a ∣ j
    · rw [ite_eq_left haj]
      have hjeq : j = a * (j / a) := (Nat.mul_div_cancel' haj).symm
      have hpred : ∀ ν : Fin s → ℕ, (a * ∑ i, ν i = j * (p - 1)) ↔
          (∑ i, ν i = (j / a) * (p - 1)) := by
        intro ν
        constructor
        · intro h
          rw [hjeq, mul_assoc] at h
          exact mul_left_cancel₀ (ne_of_gt ha) h
        · intro h
          rw [hjeq, h, mul_assoc]
      have hfilter : (Fintype.piFinset fun _ : Fin s => Finset.Icc 1 k).filter
            (fun ν => a * ∑ i, ν i = j * (p - 1))
          = (Fintype.piFinset fun _ : Fin s => Finset.Icc 1 k).filter
            (fun ν => ∑ i, ν i = (j / a) * (p - 1)) := by
        rw [Finset.ext_iff]
        intro ν
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1, (hpred ν).mp h.2⟩, fun h => ⟨h.1, (hpred ν).mpr h.2⟩⟩
      rw [hfilter]
    · rw [ite_eq_right haj]
      have hempty : (Fintype.piFinset fun _ : Fin s => Finset.Icc 1 k).filter
          (fun ν => a * ∑ i, ν i = j * (p - 1)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ν _ hcon
        have hdvd : a ∣ j * (p - 1) := by
          rw [← hcon]
          exact dvd_mul_right a _
        exact haj (hap.dvd_of_dvd_mul_right hdvd)
      rw [hempty, Finset.sum_empty]
  have key : (∑ j ∈ Finset.Icc 1 (a * k * s / (p - 1)),
        ∑ ω ∈ (Fintype.piFinset fun _ : Fin s => (Finset.Icc 1 k).image (a * ·)).filter
            (fun ω => ∑ i, ω i = j * (p - 1)),
          (∏ i, ω i) ^ t)
      = a ^ (s * t) * (∑ j ∈ Finset.Icc 1 (k * s / (p - 1)),
        ∑ ν ∈ (Fintype.piFinset fun _ : Fin s => Finset.Icc 1 k).filter
            (fun ν => ∑ i, ν i = j * (p - 1)),
          (∏ i, ν i) ^ t) := by
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    congr 1
    simp only [← Finset.sum_filter]
    rw [← hdiv]
    refine Finset.sum_bij (fun j _ => j / a) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      obtain ⟨⟨hj1, hjM⟩, hdvd⟩ := hj
      obtain ⟨q, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left _ ha]
      refine ⟨Nat.pos_of_mul_pos_left hj1, ?_⟩
      exact (Nat.le_div_iff_mul_le ha).mpr (by rwa [mul_comm])
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_filter] at hj₁ hj₂
      have h' : j₁ / a = j₂ / a := h
      have e1 := Nat.mul_div_cancel' hj₁.2
      have e2 := Nat.mul_div_cancel' hj₂.2
      rw [← e1, ← e2, h']
    · intro q hq
      simp only [Finset.mem_Icc] at hq
      refine ⟨a * q, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.mul_pos ha hq.1, ?_⟩, dvd_mul_right a q⟩
        have hqa : q * a ≤ a * k * s / (p - 1) := (Nat.le_div_iff_mul_le ha).mp hq.2
        rwa [mul_comm]
      · exact Nat.mul_div_cancel_left _ ha
    · intro j _
      rfl
  rw [key]
  exact dvd_mul_of_dvd_right hbase _

end MetaMathlibExt
