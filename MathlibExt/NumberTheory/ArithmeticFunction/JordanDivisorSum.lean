/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.JordanTotient

/-!
# Divisor sums of Jordan's totient

## References

* D. Bubboloni and F. Luca, *Coprime partitions and Jordan totient functions*, §2.2.
-/

namespace ArithmeticFunction

/-- **Divisor sum of Jordan's totient.** For $k\ge0$ and $n>0$, summing $J_k(d)$ over the
positive divisors $d$ of $n$ gives $n^k$.

Source: D. Bubboloni and F. Luca, [*Coprime partitions and Jordan totient functions*](https://arxiv.org/pdf/2007.05972v3), §2.2, p. 4, (1) (definition) and p. 5, (2); the divisor-sum identity is derived here by Möbius inversion. -/
public theorem sum_jordanTotient_divisors (k : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, jordanTotient k d = n^k := by
  have h := sum_eq_iff_sum_mul_moebius_eq (f := fun i => (jordanTotient k i : ℤ))
    (g := fun i => (i : ℤ)^k)
  have hinv : ∀ m > 0, ∑ x ∈ m.divisorsAntidiagonal,
      (moebius x.1 : ℤ) * (x.2 : ℤ)^k = (jordanTotient k m : ℤ) := by
    intro m hm
    rw [jordanTotient_eq_sum_moebius hm.ne']
    exact Nat.sum_divisorsAntidiagonal' (fun i j => moebius i * (j : ℤ)^k)
  exact_mod_cast h.mpr hinv n hn

end ArithmeticFunction
