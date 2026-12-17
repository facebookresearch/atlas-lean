/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Partial Bell polynomials

The definition follows Miloud Mihoubi, *Some Congruences for the Partial Bell
Polynomials*, Journal of Integer Sequences 12 (2009), Article 09.4.1.
-/

open scoped BigOperators

namespace MetaMathlibExt

@[expose]
public section

/-- **Partial Bell polynomial.** Let $R$ be a commutative semiring, let $n, k \in \mathbb{N}$
and let $x_1, x_2, \dots$ be a sequence in $R$. The partial Bell polynomial $B_{n,k}(x)$ is
the sum, over all tuples $(m_1, \dots, m_{n+1})$ of natural numbers with
$\sum_j j\, m_j = n$ and $\sum_j m_j = k$, of
$$\frac{n!}{\prod_j m_j!\,(j!)^{m_j}} \prod_j x_j^{m_j},$$
where the quotient is a natural number, mapped into $R$.

Source: Mihoubi, *Some Congruences for the Partial Bell Polynomials*, J. Integer Seq. 12
(2009), Article 09.4.1; concept `jis_sem_a0ee8baeec8938655a1c8c9a`.
-/
def partialBellPolynomial {R : Type*} [CommSemiring R]
    (n k : ℕ) (x : ℕ → R) : R :=
  ∑ m ∈ (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (n + 1)).filter
      (fun m => (∑ i, (i.val + 1) * m i = n) ∧ ∑ i, m i = k),
    (↑(n.factorial / ∏ i, (m i).factorial * (i.val + 1).factorial ^ m i) : R) *
      ∏ i, x (i.val + 1) ^ m i

/-- **Two descriptions of the index set of a partial Bell polynomial.** For natural numbers $n$
and $k$, the tuples $\kappa : \{0, \ldots, n\} \to \mathbb{N}$ with $\sum_i \kappa_i = k$ and
$\sum_i (i + 1) \kappa_i = n$ are the same whether drawn from all tuples with sum $k$ or from
the tuples with entries at most $n$, the index set of `partialBellPolynomial n k`. -/
theorem filter_piAntidiag_eq_filter_piFinset (n k : ℕ) :
    (Finset.univ.piAntidiag k).filter (fun κ : Fin (n + 1) → ℕ => n = ∑ i, (κ i) * (i.val + 1))
      = (Fintype.piFinset (fun _ : Fin (n + 1) => Finset.range (n + 1))).filter
          (fun j => (∑ i, j i = k) ∧ (∑ i, (i.val + 1) * j i = n)) := by
  ext κ
  simp only [Finset.mem_filter, Finset.mem_piAntidiag, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨⟨hsum, _⟩, hn⟩
    refine ⟨fun i => ?_, hsum, ?_⟩
    · have hle : κ i ≤ ∑ j, (κ j) * (j.val + 1) := by
        calc κ i ≤ (κ i) * (i.val + 1) := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ ∑ j, (κ j) * (j.val + 1) :=
              Finset.single_le_sum (f := fun j => κ j * (j.val + 1))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · calc ∑ i, (i.val + 1) * κ i
            = ∑ i, κ i * (i.val + 1) := Finset.sum_congr rfl (fun i _ => Nat.mul_comm _ _)
        _ = n := hn.symm
  · rintro ⟨_, hsum, hn⟩
    refine ⟨⟨hsum, fun i _ => Finset.mem_univ i⟩, ?_⟩
    calc n = ∑ i, (i.val + 1) * κ i := hn.symm
      _ = ∑ i, κ i * (i.val + 1) := Finset.sum_congr rfl (fun i _ => Nat.mul_comm _ _)

/-- **The coefficients of a partial Bell polynomial are integers.** If
$m : \{0, \ldots, n\} \to \mathbb{N}$ satisfies $\sum_i (i + 1) m_i = n$, then
$\prod_i m_i!\,((i + 1)!)^{m_i}$ divides $n!$, so the quotient in each summand of
`partialBellPolynomial` is exact. -/
theorem prod_factorial_mul_factorial_pow_dvd_factorial {n : ℕ} (m : Fin (n + 1) → ℕ)
    (hm : ∑ i, (i.val + 1) * m i = n) :
    ∏ i, (m i).factorial * (i.val + 1).factorial ^ m i ∣ n.factorial := by
  calc ∏ i, (m i).factorial * (i.val + 1).factorial ^ m i
      ∣ ∏ i, ((i.val + 1) * m i).factorial := Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
        Dvd.intro_left (Nat.uniformBell (m i) (i.val + 1)) (by
          rw [mul_comm (i.val + 1), ← Nat.uniformBell_mul_eq (m i) (Nat.succ_ne_zero i.val)]
          ring)
    _ ∣ (∑ i, (i.val + 1) * m i).factorial := Nat.prod_factorial_dvd_factorial_sum _ _
    _ = n.factorial := by rw [hm]

end

end MetaMathlibExt
