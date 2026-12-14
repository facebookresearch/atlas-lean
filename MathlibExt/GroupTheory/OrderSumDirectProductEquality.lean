/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SumOfElementOrders
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Equality in the direct-product order-sum bound

For finite groups `G` and `H`, the order of `(g, h)` is the least common multiple of the orders of
`g` and `h` (`Prod.orderOf`), at most their product, so `ψ(G × H) ≤ ψ(G) ψ(H)`, with equality
exactly when every pair of element orders is coprime. That holds when `|G|` and `|H|` are coprime;
if a prime `p` divides both, Cauchy's theorem (`exists_prime_orderOf_dvd_card`) gives a pair of
elements of order `p`, whose least common multiple `p` is less than `p * p`.

Source: M. Baniasad Azad and B. Khosravi, *On two conjectures about the sum of element orders*,
arXiv:1905.00815, Lemma 1.4.
-/

namespace MetaMathlibExt

open Group

@[expose] public section

/-- **Equality in the direct-product order-sum bound.** For finite groups $G$ and $H$,
$\psi(G \times H) = \psi(G)\psi(H)$ if and only if $\gcd(|G|, |H|) = 1$. Thus the order sum is
multiplicative on direct products of coprime orders. The trivial factor is allowed.

Here $\psi$ is `Group.sumOfElementOrders`.

Source: M. Baniasad Azad and B. Khosravi, *On two conjectures about the sum of element orders*,
arXiv:1905.00815, Lemma 1.4; M. Tărnăuceanu, *Detecting structural properties of finite groups by
the sum of element orders*, arXiv:1904.03340, Lemma 1.2(2),(3). -/
public theorem sumOfElementOrders_prod_eq_mul_iff_coprime (G H : Type*) [Group G] [Fintype G]
    [Group H] [Fintype H] :
    sumOfElementOrders (G × H) = sumOfElementOrders G * sumOfElementOrders H ↔
      Nat.Coprime (Fintype.card G) (Fintype.card H) := by
  have hprod : sumOfElementOrders G * sumOfElementOrders H =
      ∑ x : G × H, orderOf x.1 * orderOf x.2 := by
    simp only [sumOfElementOrders, Finset.sum_mul_sum, Fintype.sum_prod_type]
  have hlcm : sumOfElementOrders (G × H) =
      ∑ x : G × H, Nat.lcm (orderOf x.1) (orderOf x.2) := by
    simp only [sumOfElementOrders, Prod.orderOf]
  have hle : ∀ x : G × H, Nat.lcm (orderOf x.1) (orderOf x.2) ≤ orderOf x.1 * orderOf x.2 :=
    fun x => Nat.le_of_dvd (Nat.mul_pos (orderOf_pos _) (orderOf_pos _))
      (Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
  rw [hlcm, hprod, Finset.sum_eq_sum_iff_of_le (fun x _ => hle x)]
  constructor
  · intro h
    by_contra hcop
    obtain ⟨p, hp, hpG, hpH⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hpG
    obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card p hpH
    have hgk := h (g, k) (Finset.mem_univ _)
    simp only [hg, hk, Nat.lcm_self] at hgk
    have : p * 1 = p * p := by rw [mul_one]; exact hgk
    have := Nat.eq_of_mul_eq_mul_left hp.pos this
    exact hp.one_lt.ne this
  · intro hcop x _
    exact Nat.Coprime.lcm_eq_mul
      ((hcop.coprime_dvd_left orderOf_dvd_card).coprime_dvd_right orderOf_dvd_card)

end

end MetaMathlibExt
