/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.BigOperators.Intervals
import MathlibExt.NumberTheory.PowerSumVanishing
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The first congruence of Erdős and Moser

## References

* J. Sondow and K. MacMillan, [*Reducing the Erdős–Moser equation modulo $k$ and $k^2$*](https://arxiv.org/abs/1011.2154v1),
  §2, Theorem 1 and Corollary 1, p. 2.
* K. MacMillan and J. Sondow, [*Divisibility of power sums and the generalized Erdős–Moser equation*](https://arxiv.org/abs/1010.2275v4),
  §2, Proposition 2, p. 3.
-/

namespace MetaMathlibExt

open Finset

private abbrev A (k n : ℕ) := ∑ j ∈ range k, (j + 1) ^ n

private lemma block_cast (p q n : ℕ) : (A (q * p) n : ZMod p) = q * (A p n : ZMod p) := by
  induction q with
  | zero => simp [A]
  | succ q ih =>
    rw [Nat.succ_mul,A,sum_range_add,Nat.cast_add]
    change (A (q * p) n : ZMod p) + _ = _
    rw [ih]; simp [A,Nat.cast_sum,add_mul]

private lemma base_cast (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    (A p n : ZMod p) = if p - 1 ∣ n then -1 else 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hI : A p n = ∑ j ∈ Icc 1 p, j ^ n := by
    rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]; simp [A,add_comm]
  by_cases hd : p - 1 ∣ n
  · rw [ite_eq_left hd]; dsimp [A]; rw [Nat.cast_sum]
    obtain ⟨a,ha⟩ : ∃ a, p = a + 1 := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [congrArg (fun t : ℕ ↦ ∑ x ∈ range t, (((x + 1) ^ n:ℕ):ZMod p)) ha,sum_range_succ]
    rw [← ha]
    simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_one,ZMod.natCast_self,zero_pow hn.ne',add_zero]
    have H : ∀ j ∈ range a, ((j:ZMod p) + 1) ^ n = 1 := by
      intro j hj
      have hpos : 0 < j + 1 := by omega
      have hlt : j + 1 < p := by have := mem_range.mp hj; omega
      have H := ZMod.pow_card_sub_one_eq_one (a := ((j + 1:ℕ):ZMod p))
        (fun h ↦ Nat.not_dvd_of_pos_of_lt hpos hlt ((ZMod.natCast_eq_zero_iff ..).mp h))
      obtain ⟨b,rfl⟩ := hd; rw [pow_mul]; push_cast at H; simp [H]
    rw [sum_congr rfl H,sum_const,card_range,nsmul_eq_mul,mul_one]
    have H : (a:ZMod p) + 1 = 0 := by
      exact_mod_cast ((congrArg (Nat.cast : ℕ → ZMod p) ha).symm.trans (ZMod.natCast_self p))
    linear_combination H
  · rw [ite_eq_right hd,ZMod.natCast_eq_zero_iff,hI]
    exact_mod_cast powerSum_vanishing_mod_prime p hp n (fun _ ↦ hd)

private lemma at_factor {p k n : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ k) :
    (A k n : ZMod p) = (k / p:ℕ) * (if p - 1 ∣ n then (-1 : ZMod p) else 0) := by
  nth_rw 1 [← Nat.div_mul_cancel hd]; rw [block_cast,base_cast p n hp hn]

private lemma squarefree_of_cofactor {k : ℕ}
    (H : ∀ p : ℕ, p.Prime → p ∣ k → p ∣ k / p + 1) : Squarefree k := by
  apply Nat.squarefree_iff_prime_squarefree.mpr; intro p hp hs
  have hpk := dvd_trans (dvd_mul_right p p) hs
  have hd := H p hp hpk
  have hd' := (Nat.dvd_div_iff_mul_dvd hpk).mpr hs
  exact hp.not_dvd_one ((Nat.dvd_add_right hd').mp hd)

private lemma right_one (k n : ℕ) : (k + 1) ^ n ≡ 1 [MOD k] := by
  have h : k + 1 ≡ 1 [MOD k] := by simp [Nat.ModEq]
  simpa using h.pow n

/-- **First Erdős–Moser congruence.** For $n,k>0$, the sum $1^n+\cdots+k^n$ is congruent
to $(k+1)^n$ modulo $k$ if and only if each prime $p\mid k$ satisfies both $p-1\mid n$
and $p\mid(k/p+1)$. A modulus satisfying the congruence is squarefree.

Source: J. Sondow and K. MacMillan, [*Reducing the Erdős–Moser equation modulo $k$ and $k^2$*](https://arxiv.org/abs/1011.2154v1),
§2, Theorem 1, p. 2. -/
public theorem erdos_moser_first_reduction {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    ((∑ j ∈ range k, (j + 1) ^ n) ≡ (k + 1) ^ n [MOD k]) ↔
      ∀ p : ℕ, p.Prime → p ∣ k → p - 1 ∣ n ∧ p ∣ k / p + 1 := by
  change A k n ≡ _ [MOD k] ↔ _
  have local_iff (p : ℕ) (hp : p.Prime) (hd : p ∣ k) :
      A k n ≡ 1 [MOD p] ↔ p - 1 ∣ n ∧ p ∣ k / p + 1 := by
    let _ : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one,at_factor hp hn hd,
      ← ZMod.natCast_eq_zero_iff (k / p + 1) p]
    push_cast
    by_cases h : p - 1 ∣ n
    · simp only [h,ite_true,true_and,mul_neg,mul_one]
      constructor <;> intro H <;> linear_combination -H
    · simp [h]
  constructor
  · intro h
    have H p hp hd := (local_iff p hp hd).mp ((h.trans (right_one k n)).of_dvd hd)
    exact H
  · intro H
    have hfree := squarefree_of_cofactor (fun p hp hd ↦ (H p hp hd).2)
    apply Nat.ModEq.trans _ (right_one k n).symm
    have hpos : 1 ≤ A k n := by
      calc
        _ = (0 + 1) ^ n := by simp
        _ ≤ _ := single_le_sum (f := fun j : ℕ ↦ (j + 1) ^ n) (fun _ _ ↦ Nat.zero_le _)
          (mem_range.mpr hk)
    apply Nat.ModEq.symm; apply (Nat.modEq_iff_dvd' hpos).mpr
    nth_rw 1 [← Nat.prod_primeFactors_of_squarefree hfree]
    change k.primeFactors.prod id ∣ _
    rw [← Finset.lcm_eq_prod (s := k.primeFactors) (f := id) (by
      intro p hp q hq hh
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hh)]
    apply Finset.lcm_dvd; intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    exact (Nat.modEq_iff_dvd' hpos).mp ((local_iff p hprime hd).mpr (H p hprime hd)).symm


/-- **Squarefree moduli in the first Erdős–Moser congruence.** For positive $k,n$, if
$1^n+\cdots+k^n\equiv(k+1)^n\pmod{k}$, then $k$ is squarefree.

Source: J. Sondow and K. MacMillan, [*Reducing the Erdős–Moser equation modulo $k$ and $k^2$*](https://arxiv.org/abs/1011.2154v1),
§2, Theorem 1, p. 2. -/
public theorem erdos_moser_reduction_squarefree {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hc : (∑ j ∈ range k, (j + 1) ^ n) ≡ (k + 1) ^ n [MOD k]) : Squarefree k :=
  squarefree_of_cofactor fun p hp hd ↦ ((erdos_moser_first_reduction hk hn).mp hc p hp hd).2

private lemma odd_index_small {k n : ℕ} (hk : 0 < k) (hn : Odd n)
    (hc : A k n ≡ (k + 1) ^ n [MOD k]) : k = 1 ∨ k = 2 := by
  have hn₀ : 0 < n := by obtain ⟨t,ht⟩ := hn; omega
  have hfree := erdos_moser_reduction_squarefree hk hn₀ hc
  have H := (erdos_moser_first_reduction hk hn₀).mp hc
  apply (Nat.dvd_prime Nat.prime_two).mp
  rw [← Nat.prod_primeFactors_of_squarefree hfree]
  change k.primeFactors.prod id ∣ 2
  rw [← Finset.lcm_eq_prod (s := k.primeFactors) (f := id) (by
    intro p hp q hq hh
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hh)]
  apply Finset.lcm_dvd; intro p hpk
  have hp := Nat.prime_of_mem_primeFactors hpk
  rcases hp.eq_two_or_odd with rfl|ho
  · exact dvd_rfl
  · have hd := (H p hp (Nat.dvd_of_mem_primeFactors hpk)).1
    have hx := hn.of_dvd_nat hd
    have := Nat.odd_iff.mp hx; have := hp.two_le; omega

/-- **The Erdős–Moser equation at odd exponents.** For $m>1$ and odd $n$, the equality
$1^n+\cdots+(m-1)^n=m^n$ holds if and only if $m=3$ and $n=1$.

Source: J. Sondow and K. MacMillan, [*Reducing the Erdős–Moser equation modulo $k$ and $k^2$*](https://arxiv.org/abs/1011.2154v1),
§2, Corollary 1, p. 2. -/
public theorem erdos_moser_odd_exponent_iff {m n : ℕ} (hm : 1 < m) (ho : Odd n) :
    (∑ j ∈ range (m - 1), (j + 1) ^ n) = m ^ n ↔ m = 3 ∧ n = 1 := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1,by omega⟩
  simp only [Nat.add_sub_cancel]
  refine ⟨fun h ↦ ?_,?_⟩
  · have hsmall := odd_index_small (k := k) (by omega) ho (h ▸ Nat.ModEq.refl _)
    have hn₀ : 0 < n := by obtain ⟨t,ht⟩ := ho; omega
    rcases hsmall with rfl|rfl
    · simp only [sum_range_one,zero_add,one_pow] at h
      have := Nat.one_lt_pow hn₀.ne' (by decide : 1 < 1 + 1); omega
    · refine ⟨rfl,?_⟩
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn₀.ne'
      simp only [sum_range_succ,sum_range_zero,zero_add,one_pow] at h
      change 1 + 2 ^ (t + 1) = 3 ^ (t + 1) at h
      by_contra! he
      have ht : 0<t := by omega
      have h₁ : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by decide) t
      have h₂ : 1 < 3 ^ t := Nat.one_lt_pow ht.ne' (by decide)
      rw [pow_succ,pow_succ] at h; omega
  · rintro ⟨hm,rfl⟩
    have hk : k = 2 := by omega
    subst k; decide

private lemma two_block {n q : ℕ} (hn : 0 < n) (he : Even n) (hq : Odd q) (a : ℕ) :
    A (2 ^ (a + 1) * q) n ≡ 2 ^ a [MOD 2 ^ (a + 1)] := by
  induction a with
  | zero =>
    change A (2 * q) n ≡ 1 [MOD 2]
    rw [mul_comm 2 q,← ZMod.natCast_eq_natCast_iff,block_cast,base_cast 2 n Nat.prime_two hn]
    have h : (q : ZMod 2) = 1 := (ZMod.natCast_eq_natCast_iff' q 1 2).mpr (Nat.odd_iff.mp hq)
    rw [h, ite_eq_left (by simp), one_mul]; decide
  | succ a ih =>
    let L := 2 ^ (a + 1) * q
    let d := 2 ^ (a + 2)
    have h₂ : (2:ZMod d) * L = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff (2 * L) d).mpr ⟨q,by dsimp [d,L]; ring⟩
    have hsq : (L:ZMod d) ^ 2 = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff (L ^ 2) d).mpr ⟨2 ^ a * q ^ 2,by dsimp [d,L]; ring⟩
    have shift (x : ZMod d) : (L + x) ^ n = x ^ n := by
      have HS : (L + x) ^ 2 = x ^ 2 := by linear_combination hsq + x * h₂
      obtain ⟨t,ht⟩ := he; rw [show n = 2 * t by omega,pow_mul,pow_mul,HS]
    have hstep : A (L + L) n ≡ 2 * A L n [MOD d] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      simp only [A,sum_range_add,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,
        Nat.cast_one,Nat.cast_ofNat]
      simp_rw [add_assoc,shift]; ring
    change A (2 ^ (a + 1 + 1) * q) n ≡ 2 ^ (a + 1) [MOD d]
    rw [show 2 ^ (a + 1 + 1) * q = L + L by dsimp [L]; ring]
    apply hstep.trans; simpa only [d,L,pow_succ' 2 a,pow_succ' 2 (a + 1)] using ih.mul_left' 2

/-- **Endpoint of an even-exponent Erdős–Moser solution.** If $m>1$, $n>0$ is even and
$1^n+\cdots+(m-1)^n=m^n$, then $m\equiv3\pmod4$.

Source: K. MacMillan and J. Sondow, [*Divisibility of power sums and the generalized Erdős–Moser equation*](https://arxiv.org/abs/1010.2275v4),
§2, Proposition 2, p. 3, for oddness of $m$; the refinement modulo four is derived here. -/
public theorem erdos_moser_even_endpoint_mod_four {m n : ℕ} (hm : 1 < m) (hn : 0 < n)
    (he : Even n) (H : (∑ j ∈ range (m - 1), (j + 1) ^ n) = m ^ n) : m % 4 = 3 := by
  have hs : A m n = 2 * m ^ n := by
    obtain ⟨k,rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1,by omega⟩
    simp only [Nat.add_sub_cancel] at H; rw [A,sum_range_succ,H,two_mul]
  have ho : Odd m := by
    obtain ⟨a,q,hq,hM⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m ≠ 0)
    cases a with
    | zero => simpa [hM] using hq
    | succ a =>
      have hmod := two_block hn he hq a
      rw [← hM,hs] at hmod
      have hd : 2 ^ (a + 1) ∣ m := ⟨q,hM⟩
      have hz := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_pow hd hn.ne') 2)
      have hdiv := Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans hz)
      have hlt : 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      exact False.elim (hlt.not_ge (Nat.le_of_dvd (by positivity) hdiv))
  obtain ⟨b,hb⟩ := ho
  have hfirst := (erdos_moser_first_reduction (k := m - 1) (by omega) hn).mp
    (show A (m - 1) n ≡ (m - 1 + 1) ^ n [MOD m - 1] by rw [show m - 1 + 1 = m by omega,A,H])
  have hd := (hfirst 2 Nat.prime_two (by omega)).2
  omega

end MetaMathlibExt
