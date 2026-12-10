/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Möbius formula for the inverse of a completely multiplicative function

## References

* A. Hildebrand, *Introduction to Analytic Number Theory*, §1.7.
-/

namespace ArithmeticFunction
open Finset

/-- **Dirichlet inverse of a completely multiplicative function.** For a completely
multiplicative arithmetic function $f$ with values in a commutative ring and $f(1)=1$,
the Dirichlet inverse has value $\mu(n)f(n)$ at every $n$.

Source: A. Hildebrand, *Introduction to Analytic Number Theory*, Math 531 lecture notes, version
2013.01.07, §1.7, Theorem 1.10(iv), p. 34, combined with the inverse of the constant function on p.
33. -/
public theorem IsCompletelyMultiplicative.dirichletInverse_eq_moebius_pmul {R : Type*}
    [CommRing R] {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative) (h1 : f 1 = 1)
    (u : Invertible (f 1)) : dirichletInverse f u = (moebius : ArithmeticFunction R).pmul f := by
  let g := (moebius : ArithmeticFunction R).pmul f
  have he : f * g = 1 := by
    ext n
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun a b => f a * g b)]
    calc
      _ = f n * ∑ d ∈ n.divisors, (moebius : ArithmeticFunction R) d := by
        rw [mul_sum]; apply sum_congr rfl; intro d hd
        have hmul := hf (n / d) d
        rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)] at hmul
        rw [hmul]; change f (n/d) * (_ * f d) = _; ring
      _ = _ := by
        rw [← coe_mul_zeta_apply, coe_moebius_mul_coe_zeta]
        by_cases hn : n = 1 <;> simp [hn, h1]
  calc
    dirichletInverse f u = dirichletInverse f u * (f * g) := by rw [he, mul_one]
    _ = g := by rw [← mul_assoc, dirichletInverse_mul_self, one_mul]

end ArithmeticFunction
