/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GeneralizedFibonacciPolynomial
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsCubeOddIndex

/-!
# Cubic-denominator series for odd-index Fibonacci numbers

The theorem `tsum_fib_cube_odd_index` gives two cubic-denominator series over
odd-index Fibonacci numbers, with totals `5` and `45 / 8`. Both are the case
`x = 1` of the polynomial identity `tsum_fibPoly_cube_odd_index`: at `x = 1` the
Fibonacci polynomials evaluate to the Fibonacci numbers and the Lucas
polynomials to the Lucas numbers.

## References

* Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
  The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
  Corollary 4.8 (`fq-2024-linzhou02172024-cor-4.8`).
-/

namespace MetaMathlibExt

open Polynomial

local notation "𝔣" => generalizedFibonacciPolynomial 0 1 X 1

local notation "𝔩" => generalizedFibonacciPolynomial 2 X X 1

-- Fibonacci polynomials at `x = 1` are the Fibonacci numbers.
private theorem fibPoly_aeval_one (n : ℕ) :
    aeval (1 : ℝ) (𝔣 n) = (Nat.fib n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih₀ ih₁ => simp [Nat.fib_add_two, ih₀, ih₁, add_comm]

-- Lucas polynomials at `x = 1` are the Lucas numbers.
private theorem lucasPoly_aeval_one (n : ℕ) :
    aeval (1 : ℝ) (𝔩 n) = (lucasNumber n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucasNumber, map_ofNat]
  | one => simp [lucasNumber]
  | more n ih₀ ih₁ => simp [lucasNumber, ih₀, ih₁]

/-- **Cubic-denominator series for odd-index Fibonacci numbers.** Let $F_n$ be the Fibonacci
numbers ($F_0 = 0$, $F_1 = 1$, $F_{n+2} = F_{n+1} + F_n$) and $L_n$ the Lucas numbers. Then, as
series of real numbers,
$$
\sum_{n \ge 1} \frac{4F_{6n+3} - 3F_{2n+1}}{(F_{2n+1}^2 - 1)^3} = 5
\quad\text{and}\quad
\sum_{n \ge 1} \frac{8L_{6n+3} + 3L_{2n+1}}{(F_{2n+1}^2 + 1)^3} = \frac{45}{8}.
$$

These are the case $x = 1$ of Corollary 4.7. The extracted record of the source prints the lower
limit of the second series as $n = 2$; with that limit the sum would be
$45/8 - 124/25 = 133/200$.

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Corollary 4.8 (`fq-2024-linzhou02172024-cor-4.8`). -/
public theorem tsum_fib_cube_odd_index :
    ∑' n : ℕ, (4 * (Nat.fib (6 * (n + 1) + 3) : ℝ) - 3 * (Nat.fib (2 * (n + 1) + 1) : ℝ)) /
        ((Nat.fib (2 * (n + 1) + 1) : ℝ) ^ 2 - 1) ^ 3 = 5 ∧
      ∑' n : ℕ, (8 * (lucasNumber (6 * (n + 1) + 3) : ℝ) +
          3 * (lucasNumber (2 * (n + 1) + 1) : ℝ)) /
          ((Nat.fib (2 * (n + 1) + 1) : ℝ) ^ 2 + 1) ^ 3 = 45 / 8 := by
  have h := tsum_fibPoly_cube_odd_index (x := (1 : ℝ)) one_pos
  norm_num only [] at h
  simpa only [← fibPoly_aeval_one, ← lucasPoly_aeval_one] using h

end MetaMathlibExt
