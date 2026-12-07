/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.IIDRepeatProbability
public import CSLibExt.Crypto.Hash.Birthday

public section

open scoped ENNReal

namespace PMF

/-- For any probability mass function `p` on a nonempty finite type `α` of cardinality `n`,
the probability that `k` independent samples from `p` are pairwise distinct is at most
`n.descFactorial k / n^k`. The uniform law `uniformFintype α` attains this bound and minimizes
the probability of a collision, expressed by `Cslib.Crypto.Birthday.collisionProb`; its exact
value is given by `Cslib.Crypto.Birthday.collisionProb_eq`.

Nonemptiness ensures that the uniform law is defined. The sample count `k` is arbitrary,
including zero and values greater than `n`.

Source: Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6, 2023, §B.1, proof of Corollary B.2. -/
theorem_wanted iidRepeatProbability_uniform_minimizes_holds
    (α : Type*) [Fintype α] [Nonempty α] (p : PMF α) (k : ℕ) :
    p.iidDistinctProbability k ≤
        ((Fintype.card α).descFactorial k : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) ^ k ∧
      (uniformFintype α).iidDistinctProbability k =
        ((Fintype.card α).descFactorial k : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) ^ k ∧
      Cslib.Crypto.Birthday.collisionProb α k ≤ (p.iidRepeatProbability k).toReal

end PMF
