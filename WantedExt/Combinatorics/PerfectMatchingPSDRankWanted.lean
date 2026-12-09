/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PerfectMatchingSlack
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Batteries.Util.ProofWanted

/-!
# Superpolynomial PSD rank of perfect-matching slack

This statement concerns the unshifted matrix, including both the edge rows and the
odd-cut rows. It uses the minimum positive order of arbitrary real PSD factors.

## References

* OpenAI, *Exponential PSD rank of positively shifted matching matrices*,
  October 5, 2026, Corollary 1.2, p. 2. Its exponential lower bound for the
  unshifted matrix with edge rows implies the superpolynomial formulation.
* `OAI.PerfectMatchingPSD.main` in the accompanying comparator records the
  superpolynomial formulation.
-/

namespace MathlibExt.Combinatorics.PerfectMatchingSlack

/-- Every fixed positive real power of the number of vertices is eventually a
strict lower bound for the real PSD rank, along the even vertex counts. -/
public theorem_wanted psdRank_superpolynomial :
    ∀ C : ℝ, 0 < C → ∃ n₀ : ℕ, 4 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → Even n → (n : ℝ) ^ C < (psdRank n : ℝ)

end MathlibExt.Combinatorics.PerfectMatchingSlack
