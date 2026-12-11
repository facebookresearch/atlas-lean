/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Prime ratios and prescribed leading decimal digits

For any fixed $0<a<b$, the interval $(at,bt)$ contains a prime for every sufficiently large
$t$. Taking $t$ to be prime or a power of ten gives two consequences of the prime number theorem.

## References

* A. J. Hildebrand, *Introduction to Analytic Number Theory*, Math 531 lecture notes,
  Fall 2005, version 2013.01.07, §3.3, Theorem 3.7(iv)–(v), pp. 93–94.
-/

open Filter Set
open scoped Topology

namespace Nat

private lemma eventually_prime_between_dilates {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ a * t < p ∧ (p : ℝ) < b * t := by
  let δ := (b - a) / (2 * a)
  have hδ : 0 < δ := _root_.div_pos (sub_pos.mpr hab) (_root_.mul_pos (by norm_num) ha)
  have he : (1 + δ) * a < b := by dsimp [δ]; field_simp; linarith
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually (eventually_exists_prime_mem_Ioc hδ),
    eventually_gt_atTop (0 : ℝ)] with t ⟨p, hp, hlo, hhi⟩ ht
  exact ⟨p, hp, hlo, hhi.trans_lt (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right he ht)⟩

/-- **Density of prime ratios.** Every positive real number belongs to the closure in $\mathbb R$
of the set of ratios $p/q$ of two primes.

Source: A. J. Hildebrand, *Introduction to Analytic Number Theory*, Math 531 lecture notes,
Fall 2005, version 2013.01.07, §3.3, Theorem 3.7(iv), pp. 93–94. -/
public theorem Ioi_subset_closure_prime_ratios :
    Ioi (0 : ℝ) ⊆ closure {r : ℝ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r = (p : ℝ) / q} := by
  intro a ha
  rw [Metric.mem_closure_iff]
  intro ε hε
  let q := Nat.nth Nat.Prime
  have hq : Tendsto (fun k ↦ (q k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  obtain ⟨k, p, hp, hlo, hhi⟩ := (hq.eventually
    (eventually_prime_between_dilates (a := a) (b := a + ε) ha (by linarith))).exists
  have hpos : 0 < (q k : ℝ) := by exact_mod_cast (Nat.prime_nth_prime k).pos
  refine ⟨p / (q k : ℝ), ⟨p, q k, hp, Nat.prime_nth_prime k, rfl⟩, ?_⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ((lt_div_iff₀ hpos).mpr hlo))]
  linarith [(div_lt_iff₀ hpos).mpr hhi]

/-- **Primes with prescribed leading digits.** For every positive integer $A$, some prime begins
with the decimal digits of $A$: there are a nonnegative integer $k$ and a prime $p$ such that
$10^k A\le p<10^k(A+1)$.

Source: A. J. Hildebrand, *Introduction to Analytic Number Theory*, Math 531 lecture notes,
Fall 2005, version 2013.01.07, §3.3, Theorem 3.7(v), pp. 93–94. -/
public theorem exists_prime_with_leading_digits {A : ℕ} (hA : 0 < A) :
    ∃ k p : ℕ, p.Prime ∧ 10 ^ k * A ≤ p ∧ p < 10 ^ k * (A + 1) := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 10)).eventually
    (eventually_prime_between_dilates (a := A) (b := A + 1) (by exact_mod_cast hA) (by linarith))
  obtain ⟨k, p, hp, hlo, hhi⟩ := h.exists
  refine ⟨k, p, hp, ?_, ?_⟩
  · rw [mul_comm]; exact_mod_cast hlo.le
  · rw [mul_comm]; exact_mod_cast hhi

end Nat
