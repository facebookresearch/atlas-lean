/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SumOfElementOrders
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.Divisors

/-!
# Prime-power formula for the cyclic order sum

For a cyclic group of order `p ^ a`, the sum of the element orders `ψ` satisfies
`(p + 1) ψ = p ^ (2a + 1) + 1`. Grouping the elements by their orders, a cyclic group of order `n`
has `φ d` elements of order `d` for each divisor `d` of `n` (`IsCyclic.card_orderOf_eq_totient`),
so `ψ = ∑_{i ≤ a} p ^ i φ (p ^ i)`, and the identity follows by induction on `a`.

Source: M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element
orders*, arXiv:1904.03340, Lemma 1.2(1).
-/

namespace MetaMathlibExt

open Group

/-- In a finite cyclic group of order `n`, the sum of the element orders is `∑_{d ∣ n} d φ(d)`. -/
private theorem sumOfElementOrders_eq_sum_divisors {G : Type*} [Group G] [Fintype G] [IsCyclic G] :
    sumOfElementOrders G = ∑ d ∈ (Fintype.card G).divisors, d * d.totient := by
  classical
  unfold sumOfElementOrders
  rw [← Finset.sum_fiberwise_of_maps_to (g := orderOf) (t := (Fintype.card G).divisors)
    (fun g _ => Nat.mem_divisors.mpr ⟨orderOf_dvd_card, Fintype.card_ne_zero⟩)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_congr rfl (fun g hg => (Finset.mem_filter.mp hg).2), Finset.sum_const,
    smul_eq_mul, IsCyclic.card_orderOf_eq_totient (Nat.mem_divisors.mp hd).1, mul_comm]

/-- The sum `∑_{i ≤ a} p ^ i φ (p ^ i)` times `p + 1` is `p ^ (2a + 1) + 1`. -/
private theorem succ_mul_sum_pow_mul_totient {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p + 1) * ∑ i ∈ Finset.range (a + 1), p ^ i * (p ^ i).totient = p ^ (2 * a + 1) + 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.totient_prime_pow_succ hp]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
    simp only [Nat.add_sub_cancel]
    ring

@[expose] public section

/-- **Prime-power formula for the cyclic order sum.** Let $p$ be a prime and let $a \ge 1$ be an
integer. Then $\psi(C_{p^a}) = \frac{p^{2a+1}+1}{p+1}$; equivalently,
$(p + 1)\,\psi(C_{p^a}) = p^{2a+1} + 1$. For example, $\psi(C_4) = 11$.

Here $C_{p^a}$ is any cyclic group of order $p^a$ and $\psi$ is `Group.sumOfElementOrders`.

Source: M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element
orders*, arXiv:1904.03340, Lemma 1.2(1). -/
public theorem succ_mul_sumOfElementOrders_of_card_eq_prime_pow {G : Type*} [Group G] [Fintype G]
    [IsCyclic G] {p a : ℕ} (hp : p.Prime) (_ha : 1 ≤ a) (hcard : Fintype.card G = p ^ a) :
    (p + 1) * sumOfElementOrders G = p ^ (2 * a + 1) + 1 := by
  rw [sumOfElementOrders_eq_sum_divisors, hcard, Nat.divisors_prime_pow hp, Finset.sum_map]
  exact succ_mul_sum_pow_mul_totient hp a

end

end MetaMathlibExt
