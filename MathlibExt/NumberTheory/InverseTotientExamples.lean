/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.NormNum

/-!
# Distinguish factorials from a family of nontotients

## References

* L. Moser, [*An Introduction to the Theory of Numbers*](http://www.trillia.com/moser-number.html), The Trillia Group, 2011, Miscellaneous Problems 28–29, p. 76.
-/

namespace Nat

open Finset

/-- **Every factorial is a totient.** For every natural $n$ there exists $x$ with
$\varphi(x)=n!$, including $n=0$.

Source: posed as an exercise in L. Moser, [*An Introduction to the Theory of Numbers*](http://www.trillia.com/moser-number.html), The Trillia Group, 2011, Miscellaneous Problems 28–29, p. 76. The witness using the radical of $n!$ is derived here. -/
public theorem exists_totient_eq_factorial (n : ℕ) : ∃ x : ℕ, x.totient = n.factorial := by
  classical
  let S := n.factorial.primeFactors
  let R := ∏ p ∈ S, p
  let C := ∏ p ∈ S, (p-1)
  have hp {p} (h : p ∈ S) := Nat.prime_of_mem_primeFactors h
  have hR : 0 < R := Finset.prod_pos (fun p h ↦ (hp h).pos)
  have hC : C ∣ n.factorial := by
    let T := S.image (fun p ↦ p-2)
    have e : C = ∏ j ∈ T, (j+1) := by
      rw [Finset.prod_image]; · apply Finset.prod_congr rfl; intro p h; have := (hp h).two_le; omega
      · intro p h q h' e; change p-2=q-2 at e; have := (hp h).two_le; have := (hp h').two_le; omega
    rw [e, Nat.factorial_eq_prod_range_add_one]
    apply Finset.prod_dvd_prod_of_subset
    intro j hj; obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hj
    have hle := (hp hp').dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp')
    have := (hp hp').two_le; exact mem_range.mpr (by omega)
  obtain ⟨k,hk⟩ := hC
  have hk₀ : k ≠ 0 := fun e ↦ n.factorial_ne_zero (by simpa [e] using hk)
  have hsub : k.primeFactors ⊆ S := by
    apply Nat.primeFactors_mono _ n.factorial_ne_zero
    exact ⟨C,by rw [mul_comm k]; exact hk⟩
  have hS : (k*R).primeFactors = S := by
    rw [Nat.primeFactors_mul hk₀ hR.ne', Nat.primeFactors_prod_primeFactors]
    exact union_eq_right.mpr hsub
  refine ⟨k*R,?_⟩
  rw [Nat.totient_eq_div_primeFactors_mul, hS]
  change (k*R/R)*C = _
  rw [Nat.mul_div_cancel _ hR, mul_comm]; exact hk.symm

/-- **Twice a positive power of seven is never a totient.** No integer $x$ satisfies
$\varphi(x)=2\cdot7^k$ when $k>0$.

Source: posed as an exercise in L. Moser, [*An Introduction to the Theory of Numbers*](http://www.trillia.com/moser-number.html), The Trillia Group, 2011, Miscellaneous Problems 28–29, p. 76. -/
public theorem totient_ne_two_mul_seven_pow (x k : ℕ) (hk : 0 < k) : x.totient ≠ 2 * 7 ^ k := by
  intro H
  have hx : x ≠ 0 := by rintro rfl; simp at H
  have h₇ : Nat.Prime 7 := by decide
  have small (p : ℕ) (h : p ∈ x.primeFactors) : p = 2 ∨ p = 3 := by
    have hp := Nat.prime_of_mem_primeFactors h
    by_cases he : p = 2; · exact Or.inl he
    have hd := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors h)
    rw [Nat.totient_prime hp,H] at hd
    obtain ⟨s,hs⟩ := hp.odd_of_ne_two he
    have hpred : p-1=2*s := by omega
    rw [hpred, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hd
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow h₇).mp hd
    have hm : 7^j % 3 = 1 := by rw [Nat.pow_mod]; simp
    have h3 : 3 ∣ p := by omega
    exact Or.inr ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3).symm
  have h7x : ¬ 7 ∣ x := fun hd ↦ by
    have hh := small 7 (Nat.mem_primeFactors.mpr ⟨h₇,hd,hx⟩); omega
  have hh : 7 ∣ x.totient := H ▸ (dvd_pow_self 7 hk.ne').trans (dvd_mul_left _ _)
  rw [Nat.totient_eq_div_primeFactors_mul] at hh
  rcases h₇.dvd_mul.mp hh with h | h
  · exact h7x (h.trans (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd x)))
  · obtain ⟨p,hp,hdiv⟩ := (h₇.prime.dvd_finsetProd_iff _).mp h
    rcases small p hp with rfl | rfl <;> norm_num at hdiv

end Nat
