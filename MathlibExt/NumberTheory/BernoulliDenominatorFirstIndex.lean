/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Scalar Bernoulli denominators and their first occurrences

## References

* C. Pomerance and S. S. Wagstaff Jr., [*The denominators of the Bernoulli numbers*](https://arxiv.org/abs/2105.13252v2),
  §1 pp. 1–2 and §2 Proposition 1, pp. 2–3.
-/

namespace MetaMathlibExt

open Finset

private abbrev T (m : ℕ) := (range (m+2)).filter (fun p ↦ p.Prime ∧ p-1 ∣ m)

private lemma mem_T {m p : ℕ} (hm : 0 < m) : p ∈ T m ↔ p.Prime ∧ p-1 ∣ m := by
  rw [mem_filter,mem_range]; constructor
  · exact And.right
  · intro h; have := Nat.le_of_dvd hm h.2; exact ⟨by omega,h⟩

/-- **Denominator product for even Bernoulli numbers.** For positive even $m$, the reduced
denominator of $B_m$ is the product of all primes $p$ for which $p-1$ divides $m$.

Source: C. Pomerance and S. S. Wagstaff Jr., [*The denominators of the Bernoulli numbers*](https://arxiv.org/abs/2105.13252v2),
§1, pp. 1–2, scalar form of the von Staudt–Clausen theorem. -/
public theorem bernoulli_den_eq_prime_product {m : ℕ} (hm : 0 < m) (he : Even m) :
    (bernoulli m).den = ∏ p ∈ (range (m+2)).filter (fun p ↦ p.Prime ∧ p-1 ∣ m), p := by
  obtain ⟨n,hn⟩ := he
  have hmn : m=2*n := by omega
  have hn₀ : 0 < n := by omega
  change _ = (T m).prod id
  apply Nat.dvd_antisymm
  · obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen n
    rw [← hmn] at hz
    have hB : bernoulli m = z - ∑ p ∈ T m, (1:ℚ)/p := eq_sub_iff_add_eq.mpr hz.symm
    rw [hB,Rat.intCast_sub_den]
    apply (Finset.Rat.den_sum_dvd_prod_den _ _).trans
    apply prod_dvd_prod_of_dvd
    intro p hp
    simp [one_div, Rat.inv_natCast_den_of_pos ((mem_T hm).mp hp).1.pos]
  · rw [← Finset.lcm_eq_prod (f := id) (by
      intro p hp q hq heq
      exact (Nat.coprime_primes ((mem_T hm).mp hp).1 ((mem_T hm).mp hq).1).mpr heq)]
    apply Finset.lcm_dvd; intro p hp
    obtain ⟨hprime,hd⟩ := (mem_T hm).mp hp
    let _ : Fact p.Prime := ⟨hprime⟩
    exact hmn ▸ Bernoulli.dvd_den_bernoulli (p := p) hn₀ (hmn ▸ hd)

private lemma den_primes {m : ℕ} (hm : 0 < m) (he : Even m) :
    (bernoulli m).den.primeFactors = T m := by
  ext p; rw [Nat.mem_primeFactors, mem_T hm]
  constructor
  · rintro ⟨hp,hd,-⟩
    rw [bernoulli_den_eq_prime_product hm he, hp.prime.dvd_finsetProd_iff] at hd
    obtain ⟨q,hq,hpq⟩ := hd
    obtain ⟨hq',hqdiv⟩ := (mem_T hm).mp hq
    exact ⟨hp,((Nat.prime_dvd_prime_iff_eq hp hq').mp hpq).symm ▸ hqdiv⟩
  · rintro ⟨hp,hd⟩
    refine ⟨hp,?_,(bernoulli m).den_ne_zero⟩
    rw [bernoulli_den_eq_prime_product hm he]
    exact dvd_prod_of_mem id ((mem_T hm).mpr ⟨hp,hd⟩)

/-- **First even index for a Bernoulli denominator.** If $m$ is positive and even and $d$
is the reduced denominator of $B_m$, the least positive even $j$ with denominator $d$ is the
least common multiple of the numbers $p-1$ for primes $p$ dividing $d$.

Source: C. Pomerance and S. S. Wagstaff Jr., [*The denominators of the Bernoulli numbers*](https://arxiv.org/abs/2105.13252v2),
§2, Proposition 1 (first assertion), pp. 2–3; the squarefree formula for $\lambda$ is on p. 2. -/
public theorem isLeast_bernoulli_den_index {m : ℕ} (hm : 0 < m) (he : Even m) :
    IsLeast {j : ℕ | 0 < j ∧ Even j ∧ (bernoulli j).den = (bernoulli m).den}
      ((bernoulli m).den.primeFactors.lcm (fun p ↦ p-1)) := by
  rw [den_primes hm he]
  let L := (T m).lcm (fun p ↦ p-1)
  have hLm : L ∣ m := Finset.lcm_dvd fun p hp ↦ ((mem_T hm).mp hp).2
  have hL₀ : 0 < L := Nat.pos_of_dvd_of_pos hLm hm
  have h₃ : 3 ∈ T m := (mem_T hm).mpr ⟨Nat.prime_three,even_iff_two_dvd.mp he⟩
  have hLe : Even L := even_iff_two_dvd.mpr (dvd_lcm h₃)
  have hTL : T L = T m := by
    ext p; rw [mem_T hL₀,mem_T hm]
    exact ⟨fun h ↦ ⟨h.1,h.2.trans hLm⟩,fun h ↦ ⟨h.1,dvd_lcm ((mem_T hm).mpr h)⟩⟩
  refine ⟨⟨hL₀,hLe,?_⟩,?_⟩
  · rw [bernoulli_den_eq_prime_product hL₀ hLe,bernoulli_den_eq_prime_product hm he]
    exact congrArg (fun s : Finset ℕ ↦ s.prod id) hTL
  · rintro j ⟨hj,hje,hd⟩
    apply Nat.le_of_dvd hj; apply Finset.lcm_dvd; intro p hp
    have hTj : T j = T m := by rw [← den_primes hj hje,hd,den_primes hm he]
    exact ((mem_T hj).mp (hTj ▸ hp)).2

end MetaMathlibExt
