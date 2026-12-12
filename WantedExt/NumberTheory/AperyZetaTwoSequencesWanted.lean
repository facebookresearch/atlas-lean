/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.PNat.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.ArithmeticFunction.BinomialPowerRealizability

@[expose] public section

namespace MetaMathlibExt

/-- **Apéry sequences for $\zeta(2)$.** The denominator sequence
$(b_n^{(2)})_{n \ge 0}$, with values in the positive integers (represented by `ℕ+`),
and numerator sequence $(a_n^{(2)})_{n \ge 0}$, with values in $\mathbb{Q}$,
are defined, for every natural number $n$, by

$$b_n^{(2)} = \sum_{k=0}^{n} \binom{n}{k}^2 \binom{n+k}{k}$$

and

$$a_n^{(2)} = \sum_{k=0}^{n} \binom{n}{k}^2 \binom{n+k}{k}
\left(2\sum_{m=1}^{n}\frac{(-1)^{m-1}}{m^2}
+ \sum_{m=1}^{k}\frac{(-1)^{n+m-1}}
{m^2\binom{n}{m}\binom{n+m}{m}}\right).$$

Empty sums vanish. The denominator formula uses `binomialPowerSeq 2 1`.

Sources: R. Apéry, *Irrationalité de $\zeta(2)$ et $\zeta(3)$*,
Astérisque 61 (1979), pp. 11–13, p. 11,
https://www.numdam.org/item/AST_1979__61__11_0/;
A. van der Poorten, *A proof that Euler missed … Apéry's proof of the irrationality
of $\zeta(3)$*, The Mathematical Intelligencer 1 (1979), no. 4, pp. 195–203,
§9, p. 201, https://doi.org/10.1007/BF03028234. -/
public def_wanted aperyZetaTwoSequences :
    { ba : (ℕ → ℕ+) × (ℕ → ℚ) //
      ∀ n : ℕ,
        (ba.1 n : ℕ) = binomialPowerSeq 2 1 n ∧
        ba.2 n = ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℚ) ^ 2 * (Nat.choose (n + k) k : ℚ) *
            (2 * (∑ m ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (m - 1) / (m : ℚ) ^ 2) +
              ∑ m ∈ Finset.Icc 1 k,
                (-1 : ℚ) ^ (n + m - 1) /
                  ((m : ℚ) ^ 2 * (Nat.choose n m : ℚ) *
                    (Nat.choose (n + m) m : ℚ))) }

end MetaMathlibExt
