/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.IIDRepeatProbability
import Batteries.Util.ProofWanted

/-!
# Uniform sampling minimizes repeats

For `k` independent draws from a law on `n` possible values, the largest probability of all
values being distinct is the uniform probability: the falling factorial divided by `n^k`.
Equivalently the uniform law minimizes the probability of a repeat.

The exact uniform formula and the complement identity are proved in
`MathlibExt.Probability.IIDRepeatProbability`; the extremal inequality is deferred here.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023.
-/

public section

open scoped ENNReal

namespace PMF

/-- The probability of distinctness for `k` i.i.d. draws from a law on `n` values is at most
`n.descFactorial k / n^k`. This bound is zero when `k > n`, since distinctness is impossible.
The uniform law attains the bound and minimizes repeat probability. -/
theorem_wanted iidRepeatProbability_uniform_minimizes (α : Type*) [Fintype α] [Nonempty α]
    (p : PMF α) (k : ℕ) :
    p.iidDistinctProbability k ≤
        ((Fintype.card α).descFactorial k : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) ^ k ∧
      (uniformFintype α).iidDistinctProbability k =
        ((Fintype.card α).descFactorial k : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) ^ k ∧
      (uniformFintype α).iidRepeatProbability k ≤ p.iidRepeatProbability k

end PMF
