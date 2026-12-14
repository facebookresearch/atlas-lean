/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SumOfElementOrders
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Prime-factorization formula for a cyclic order sum

For a cyclic group of order `n = ∏ pᵢ ^ aᵢ`, the sum of the element orders is
`∏ (pᵢ ^ (2aᵢ + 1) + 1) / (pᵢ + 1)`. It equals `∑_{d ∣ n} d φ(d)`, since a cyclic group of order
`n` has `φ d` elements of order `d` for each divisor `d` of `n`
(`IsCyclic.card_orderOf_eq_totient`); this divisor sum is a multiplicative function of `n`, and
its value at `p ^ a` is `(p ^ (2a + 1) + 1) / (p + 1)`.

Source: M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element
orders*, arXiv:1904.03340, Lemma 1.2(1),(4).
-/

namespace MetaMathlibExt

open Group ArithmeticFunction

/-- In a finite cyclic group of order `n`, the sum of the element orders is `∑_{d ∣ n} d φ(d)`. -/
private theorem sumOfElementOrders_eq_sum_divisors' {G : Type*} [Group G] [Fintype G]
    [IsCyclic G] :
    sumOfElementOrders G = ∑ d ∈ (Fintype.card G).divisors, d * d.totient := by
  classical
  unfold sumOfElementOrders
  rw [← Finset.sum_fiberwise_of_maps_to (g := orderOf) (t := (Fintype.card G).divisors)
    (fun g _ => Nat.mem_divisors.mpr ⟨orderOf_dvd_card, Fintype.card_ne_zero⟩)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_congr rfl (fun g hg => (Finset.mem_filter.mp hg).2), Finset.sum_const,
    smul_eq_mul, IsCyclic.card_orderOf_eq_totient (Nat.mem_divisors.mp hd).1, mul_comm]

/-- The sum `∑_{i ≤ a} p ^ i φ (p ^ i)` times `p + 1` is `p ^ (2a + 1) + 1`. -/
private theorem succ_mul_sum_pow_mul_totient' {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p + 1) * ∑ i ∈ Finset.range (a + 1), p ^ i * (p ^ i).totient = p ^ (2 * a + 1) + 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.totient_prime_pow_succ hp]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
    simp only [Nat.add_sub_cancel]
    ring

/-- The arithmetic function `d ↦ d φ(d)`. -/
private noncomputable def idMulTotient : ArithmeticFunction ℕ :=
  ⟨fun d => d * d.totient, by simp⟩

private theorem idMulTotient_apply (d : ℕ) : idMulTotient d = d * d.totient := rfl

private theorem isMultiplicative_idMulTotient : idMulTotient.IsMultiplicative := by
  refine ⟨by simp [idMulTotient_apply], fun {m n} hmn => ?_⟩
  simp only [idMulTotient_apply, Nat.totient_mul hmn]
  ring

@[expose] public section

/-- **Prime-factorization formula for a cyclic order sum.** Let $n = \prod_{i=1}^r p_i^{a_i}$,
where the $p_i$ are distinct primes and each $a_i \ge 1$. Then
$\psi(C_n) = \prod_{i=1}^r \frac{p_i^{2a_i+1}+1}{p_i+1}$, the products being evaluated in
$\mathbb Q$. The empty product is allowed: $r = 0$ means $n = 1$ and gives $\psi(C_1) = 1$.

Here $C_n$ is any cyclic group of order $n$, $\psi$ is `Group.sumOfElementOrders`, the $p_i$ are
the prime factors of $n$ and $a_i$ is the exponent of $p_i$ in $n$.

Source: M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element
orders*, arXiv:1904.03340, Lemma 1.2(1),(4). -/
public theorem sumOfElementOrders_eq_prod_primeFactors {G : Type*} [Group G] [Fintype G]
    [IsCyclic G] :
    (sumOfElementOrders G : ℚ) = ∏ p ∈ (Fintype.card G).primeFactors,
      (((p : ℚ) ^ (2 * (Fintype.card G).factorization p + 1) + 1) / (p + 1)) := by
  set n := Fintype.card G
  have hg : (idMulTotient * zeta).IsMultiplicative :=
    isMultiplicative_idMulTotient.mul isMultiplicative_zeta
  have hψ : sumOfElementOrders G = (idMulTotient * zeta) n := by
    rw [sumOfElementOrders_eq_sum_divisors', mul_zeta_apply]
    rfl
  rw [hψ, IsMultiplicative.multiplicative_factorization (idMulTotient * zeta) hg
    Fintype.card_ne_zero, Finsupp.prod,
    Nat.support_factorization, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hval : (p + 1) * (idMulTotient * zeta) (p ^ n.factorization p) =
      p ^ (2 * n.factorization p + 1) + 1 := by
    rw [mul_zeta_apply, Nat.divisors_prime_pow hpp, Finset.sum_map]
    exact succ_mul_sum_pow_mul_totient' hpp _
  have hpos : (p : ℚ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff hpos, mul_comm]
  exact_mod_cast hval

end

end MetaMathlibExt
