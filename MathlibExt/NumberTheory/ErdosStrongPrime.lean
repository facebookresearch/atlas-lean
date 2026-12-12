/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosProblem1196
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Erdős-strong primes

The Erdős sum `f(B) = ∑_{b ∈ B} 1/(b log b)` of a set of natural numbers, the slices of a set by
least prime factor, and the primes that are Erdős strong.
-/

@[expose] public section

open scoped ENNReal

namespace MathlibExt.NumberTheory.ErdosStrongPrime

open MathlibExt.NumberTheory.ErdosProblem1196Wanted

/-- **Erdős primitive-set sum and Erdős-strong primes.** For a set `B` of natural numbers, its
Erdős sum is `f(B) = ∑_{b ∈ B} 1/(b log b)`, a sum of extended nonnegative reals with value in
`[0, ∞]`, where `log` is the natural logarithm. For a set `A` and a prime `p`, the slice `A_p`
is the set of the elements of `A` whose smallest prime factor is `p`. A natural number `p` is
Erdős strong when `p` is prime and `f(A_p) ≤ f({p})` for every primitive set `A` of integers
`≥ 2`, that is, every set of integers `≥ 2` in which no element divides a different element.

Source: J. D. Lichtman, *A proof of the Erdős primitive set conjecture*, Forum Math. Pi 11 (2023),
e18, Section 1: the slices `A_p` of a primitive set by least prime factor, and the definition of
an Erdős-strong prime `p` by the inequality `f(A_p) ≤ f({p})` for all primitive `A`. -/
def IsErdosStrong (p : ℕ) : Prop :=
  let f : Set ℕ → ℝ≥0∞ := fun B => ∑' b : B, ENNReal.ofReal (1 / ((b : ℝ) * Real.log b))
  let slice : Set ℕ → Set ℕ := fun A => {a ∈ A | Nat.minFac a = p}
  p.Prime ∧ ∀ A : Set ℕ, (∀ a ∈ A, 2 ≤ a) → IsPrimitive A → f (slice A) ≤ f {p}

end MathlibExt.NumberTheory.ErdosStrongPrime
