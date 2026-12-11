/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.BigOperators.Fin

/-!
# A floor-weighted sum of the Liouville function

## References

* P. Humphries, S. M. Shekatkar and T. A. Wong, *Biases in prime factorizations and Liouville
  functions for arithmetic progressions*, §2.1.1, <https://arxiv.org/pdf/1704.07979v2>.
-/

namespace ArithmeticFunction
open Finset

private lemma sq_iff {a b : ℕ} (hc : a.Coprime b) :
    IsSquare (a*b) ↔ IsSquare a ∧ IsSquare b := by
  refine ⟨fun ⟨r, hr⟩ => ?_, fun ⟨ha, hb⟩ => ha.mul hb⟩
  have fac {x y : ℕ} (h : x.Coprime y) (he : x*y=r*r) : IsSquare x := by
    obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h)
      (by simpa [sq] using he : x*y=r^2)
    exact ⟨u, by simpa [sq] using hu⟩
  exact ⟨fac hc hr, fac hc.symm ((mul_comm ..).trans hr)⟩

private lemma square_term {n : ℕ} (hn : n ≠ 0) :
    (liouville * (zeta : ArithmeticFunction ℤ)) n = if IsSquare n then 1 else 0 := by
  have hmult := isMultiplicative_liouville.mul (R := ℤ) isMultiplicative_zeta.natCast
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => simp [hmult.map_one]
  | prime_pow p e hp he =>
    have hsq : IsSquare (p^e) ↔ Even e := by
      refine ⟨fun h => ?_, fun h => h.isSquare_pow p⟩
      simpa [hp.factorization_pow] using Nat.isSquare_iff_even_factorization.mp h p hp
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simp only [hsq]
    simp_rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
    rw [← Fin.sum_univ_eq_sum_range, Fin.sum_neg_one_pow]
    by_cases h : Even e <;> simp [Nat.even_add_one, h]
  | coprime a b ha hb hc ia ib =>
    rw [hmult.map_mul_of_coprime hc, ia (by omega), ib (by omega)]
    simp only [sq_iff hc]
    split_ifs <;> simp_all

/-- **Liouville floor sum.** For every nonnegative integer $N$,
$\sum_{1\le n\le N}\lambda(n)\lfloor N/n\rfloor=\lfloor\sqrt N\rfloor$.

Source: P. Humphries, S. M. Shekatkar and T. A. Wong, *Biases in prime factorizations and
Liouville functions for arithmetic progressions*, §2.1.1, "Divisor sum", equation (2.1), p. 7,
<https://arxiv.org/pdf/1704.07979v2>. The source identifies the sum of $\lambda(d)$ over the divisors of $m$
with the indicator of a perfect square. The floor-sum identity is derived here by summing over
$1\le m\le N$: each $d$ occurs $\lfloor N/d\rfloor$ times, and there are $\lfloor\sqrt N\rfloor$
squares. -/
public theorem sum_liouville_mul_floor (N : ℕ) :
    ∑ n ∈ Ioc 0 N, liouville n * ((N / n : ℕ) : ℤ) = N.sqrt := by
  rw [← sum_Ioc_mul_zeta_eq_sum]
  trans ∑ n ∈ Ioc 0 N, if IsSquare n then (1 : ℤ) else 0
  · exact sum_congr rfl fun n hn => square_term (mem_Ioc.mp hn).1.ne'
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  apply congrArg (Nat.cast : ℕ → ℤ)
  conv_rhs => rw [show N.sqrt = #(Ioc 0 N.sqrt) by simp]
  symm
  apply card_bij (fun n _ => n^2)
  · intro n hn; obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pow_pos hlo _, Nat.le_sqrt'.mp hhi⟩, IsSquare.sq n⟩
  · intro a _ b _ h; exact Nat.pow_left_injective (by decide : 2 ≠ 0) h
  · intro b hb; obtain ⟨⟨hlo, hhi⟩, ⟨u, rfl⟩⟩ := mem_filter.mp hb |>.imp_left mem_Ioc.mp
    exact ⟨u, mem_Ioc.mpr ⟨Nat.pos_of_ne_zero (fun h => by simp [h] at hlo), Nat.le_sqrt.mpr hhi⟩,
      sq u⟩

end ArithmeticFunction
