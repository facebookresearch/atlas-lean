/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Prime repunits in perfect-power bases

## References

* Keith Conrad, [*Patterns in primes*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/prime-patterns-1.pdf#page=11),
  November 2026 version, §4, Theorems 4.8–4.9, pp. 10–11.
-/

namespace Nat

open Finset Polynomial

private theorem not_prime_repunit_pow_prime {c p ℓ : ℕ} (hc : 1 < c) (hp : p.Prime)
    (hℓ : ℓ.Prime) (hne : ℓ ≠ p) : ¬ (∑ i ∈ range p, (c ^ ℓ) ^ i).Prime := by
  let : Fact p.Prime := ⟨hp⟩
  have he := congrArg (fun f : ℤ[X] ↦ f.eval (c : ℤ))
    (cyclotomic_expand_eq_cyclotomic_mul hℓ
      (fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp h)) ℤ)
  simp only [expand_eval, eval_mul] at he
  have hnat : (∑ i ∈ range p, (c ^ ℓ) ^ i) =
      ((cyclotomic (p * ℓ) ℤ).eval (c : ℤ)).natAbs * ((cyclotomic p ℤ).eval (c : ℤ)).natAbs := by
    rw [← Int.natAbs_mul, ← he, cyclotomic_prime]
    simp only [eval_finsetSum, eval_pow, eval_X]
    norm_cast
  have hlarge (n : ℕ) (hn : 1 < n) : 1 < ((cyclotomic n ℤ).eval (c : ℤ)).natAbs :=
    lt_of_le_of_lt (by omega) (sub_one_lt_natAbs_cyclotomic_eval hn hc.ne')
  rw [hnat, Nat.prime_mul_iff]
  have h₁ := hlarge _ hp.one_lt
  have h₂ := hlarge _ (show 1 < p * ℓ from one_lt_mul_of_lt_of_le hp.one_lt hℓ.one_le)
  omega

/-- **Perfect-power bases of prime repunits.** Let $p$ be prime and $b,k\ge2$ be natural
numbers. If the repunit of length $p$ in base $b^k$ is prime, then $k$ is a power of $p$.

Source: Keith Conrad, [*Patterns in primes*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/prime-patterns-1.pdf#page=11),
Theorem 4.9, p. 11. -/
public theorem exists_eq_prime_pow_of_prime_repunit {p b k : ℕ} (hp : p.Prime) (hb : 2 ≤ b)
    (hk : 2 ≤ k) (h : (∑ i ∈ range p, (b ^ k) ^ i).Prime) : ∃ j : ℕ, k = p ^ j := by
  have hone {ℓ : ℕ} (hℓ : ℓ ∈ k.primeFactors) : ℓ = p := by
    by_contra hne
    obtain ⟨t, ht⟩ := Nat.dvd_of_mem_primeFactors hℓ
    have ht₀ : t ≠ 0 := by rintro rfl; simp at ht; omega
    apply not_prime_repunit_pow_prime (one_lt_pow₀ hb ht₀) hp (Nat.prime_of_mem_primeFactors hℓ) hne
    simpa only [ht, Nat.mul_comm ℓ t, pow_mul] using h
  refine ⟨k.factorization p, ?_⟩
  calc
    k = ∏ q ∈ k.primeFactors, q ^ k.factorization q :=
      Nat.prod_primeFactors_pow_factorization (by omega)
    _ = p ^ k.factorization p := Finset.prod_eq_single p
      (fun q hq hne ↦ (hne (hone hq)).elim) (fun hp' ↦ by
        have hm : k.minFac ∈ k.primeFactors := Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd k, by omega⟩
        exact (hp' (hone hm ▸ hm)).elim)

end Nat
