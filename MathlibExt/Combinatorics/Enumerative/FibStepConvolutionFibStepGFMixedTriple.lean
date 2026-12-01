/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.Combinatorics.Enumerative.FibStepConvolution
public import MathlibExt.NumberTheory.PellNumberSequence
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

/-!
# Generating-function form of the triple convolution with two consecutive step sequences

This module proves `fibStepGF_mixed_triple`: for natural numbers `m ≥ 1` and `p ≥ 1`, the
generating functions `fibStepGF` of the Fibonacci step numbers satisfy `X^m F^{(m)} F^{(m+1)}
F^{(p)} = F^{(p)} F^{(m+1)} - F^{(p)} F^{(m)}` in `ℚ⟦X⟧`.

Source: Robert Frontczak and Karol Gryszka, "General Convolution Sums Involving Fibonacci
`m`-Step Numbers", *Journal of Integer Sequences* 27 (2024), Article 24.8.8
(<https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.tex>), Theorem 25.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

-- The lower bounds match the source statement; the step-difference identity needs no hypothesis.
set_option linter.unusedVariables false in
/-- **Generating-function form of the triple convolution with two consecutive step sequences.**
For a natural number $s$ let $F^{(s)}(X) = \sum_{n \ge 0} F^{(s)}_n X^n$ be the ordinary
generating function, with rational coefficients, of the Fibonacci $s$-step numbers
$F^{(s)}_n$. For all natural numbers $m \ge 1$ and $p \ge 1$, the formal power series over
$\mathbb{Q}$ satisfy
$$
X^m F^{(m)}(X) F^{(m+1)}(X) F^{(p)}(X) = F^{(p)}(X) F^{(m+1)}(X) - F^{(p)}(X) F^{(m)}(X).
$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 25. -/
theorem fibStepGF_mixed_triple (m p : ℕ) (hm : 1 ≤ m)
    (hp : 1 ≤ p) :
    PowerSeries.X ^ m * fibStepGF m * fibStepGF (m + 1) *
        fibStepGF p =
      fibStepGF p * fibStepGF (m + 1) - fibStepGF p * fibStepGF m := by
  have hX : (1 - X : PowerSeries ℚ) ≠ 0 := fun h => by simpa using congrArg (coeff 0) h
  have hsub : fibStepGF (m + 1) - fibStepGF m = X ^ m * fibStepGF m * fibStepGF (m + 1) :=
    mul_left_cancel₀ hX (by linear_combination fibStepGF_sub_scaled m 1)
  linear_combination -fibStepGF p * hsub

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
