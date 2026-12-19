/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.FibStepConvolution
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Ancestor counts under nth-cousin mating and n-anacci numbers (wanted statement)

When every mating is between `n`th cousins, the two parents of each individual have one pair of
ancestors in common, `g = n + 1` generations above them, so the count of different ancestors `t`
generations back doubles each generation except for the pairs counted twice. These counts
`A g t` satisfy an inhomogeneous recurrence of the `n`-anacci type, the second-cousin counts are
$2f_{t+2} - 2$ for $t \ge 1$, with $f$ the Fibonacci numbers, and their generating function factors
through the generating function `fibStepGF (g - 1)` of the `(g - 1)`-step Fibonacci numbers. The
ratio of successive counts tends to the reciprocal of the root of smallest modulus (the positive
root) of `1 - z - ⋯ - z ^ n`, which decreases to `1 / 2` as `n` grows, so that limit increases to
the outbred value `2`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology PowerSeries MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

namespace WantedExt.Biology.NthCousinAncestorCountsWanted

/-- **Ancestor counts under nth-cousin mating and n-anacci numbers.** For integers $g \ge 1$
and $t \ge 0$ let $A_t = A_t^{(g)}$ be given by $A_t = 2^t$ for $0 \le t \le g$ and
$A_t = 2A_{t-1} - A_{t-g}$ for $t \ge g + 1$: how many different ancestors an individual has $t$
generations back when every mating in the population is between $n$th cousins, the two parents
having one pair of ancestors in common, $g = n + 1$ generations above them. For $n \ge 1$ let
$F_n(z) = z / (1 - z - z^2 - \dots - z^n)$, the generating function of the $n$-anacci numbers,
whose singularities are the roots of $Q_n(z) = 1 - z - z^2 - \dots - z^n$. Then:

1. for $g \ge 2$ and $t \ge g + 1$, $A_t = \sum_{i=1}^{g-1} A_{t-i} + 2$;
2. for $g = 3$ and $t \ge 1$, $A_t = 2f_{t+2} - 2$, where $f$ is the Fibonacci sequence,
   $f_0 = 0$ and $f_1 = 1$;
3. for $g \ge 1$ the generating function $G_g(z) = \sum_{t \ge 0} A_t z^t$, as a formal power
   series, satisfies $G_g(z)\,(1 - 2z + z^g) = 1 + z^g$ and
   $z(1 - z)\,G_g(z) = (1 + z^g)\,F_{g-1}(z)$, where $F_0(z) = z$;
4. for every $n \ge 1$ there is a positive number $c_n$ that is a root of $Q_n$ while every other
   complex root of $Q_n$ has a strictly larger modulus, so that $c_n$ is the singularity of $F_n$
   of smallest modulus; and $c_{n+1} < c_n$ for every $n \ge 1$, $c_n \to \frac12$, for
   $A_t = A_t^{(n+1)}$ the limit $\lim_{t \to \infty} A_t / A_{t-1}$ is $1 / c_n$, and these
   limits increase with $n$ and tend to $2$.

Source: [E. Heinrich Mora and N. A. Rosenberg, *An $n$th-cousin mating model and the $n$-anacci
numbers* (§2.2, eq. 2, Propositions 1, 3 and 4, Corollary 2, eqs. 6 and 7, and
§5)][heinrichmora2025anacci], which states the generating function only for $g = n + 1$ with
$n \ge 1$, so not for $g = 1$, and does not define $F_0$, and takes the singularity of $F_n$ of
smallest modulus to be one positive number without proving that no other singularity has the same
modulus. The model and the recurrence for $A_t$ are from [J. Lachance, *Inbreeding, pedigree size,
and the most recent common ancestor of humanity* (eq. 1)][lachance2009inbreeding], which the
source recalls in §2.2, eq. 2. -/
theorem_wanted nth_cousin_ancestor_counts (A : ℕ → ℕ → ℤ)
    (hinit : ∀ g t : ℕ, 1 ≤ g → t ≤ g → A g t = 2 ^ t)
    (hrec : ∀ g t : ℕ, 1 ≤ g → g + 1 ≤ t → A g t = 2 * A g (t - 1) - A g (t - g)) :
    (∀ g t : ℕ, 2 ≤ g → g + 1 ≤ t → A g t = ∑ i ∈ Finset.Icc 1 (g - 1), A g (t - i) + 2) ∧
    (∀ t : ℕ, 1 ≤ t → A 3 t = 2 * (Nat.fib (t + 2) : ℤ) - 2) ∧
    (∀ g : ℕ, 1 ≤ g →
      PowerSeries.mk (fun t => (A g t : ℚ)) * (1 - 2 * X + X ^ g) = 1 + X ^ g ∧
      X * (1 - X) * PowerSeries.mk (fun t => (A g t : ℚ)) = (1 + X ^ g) * fibStepGF (g - 1)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ c : ℝ, 0 < c ∧ 1 - ∑ j ∈ Finset.Icc 1 n, (c : ℂ) ^ j = 0 ∧
      ∀ z : ℂ, 1 - ∑ j ∈ Finset.Icc 1 n, z ^ j = 0 → z ≠ c → c < ‖z‖) ∧
    ∀ c : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 1 - ∑ j ∈ Finset.Icc 1 n, (c n : ℂ) ^ j = 0 ∧
        ∀ z : ℂ, 1 - ∑ j ∈ Finset.Icc 1 n, z ^ j = 0 → ‖(c n : ℂ)‖ ≤ ‖z‖) →
      (∀ n : ℕ, 1 ≤ n → c (n + 1) < c n) ∧ Tendsto c atTop (𝓝 (1 / 2)) ∧
      (∀ n : ℕ, 1 ≤ n →
        Tendsto (fun t : ℕ => (A (n + 1) (t + 1) : ℝ) / A (n + 1) t) atTop (𝓝 (1 / c n))) ∧
      (∀ n : ℕ, 1 ≤ n → 1 / c n < 1 / c (n + 1)) ∧ Tendsto (fun n => 1 / c n) atTop (𝓝 2)

end WantedExt.Biology.NthCousinAncestorCountsWanted
