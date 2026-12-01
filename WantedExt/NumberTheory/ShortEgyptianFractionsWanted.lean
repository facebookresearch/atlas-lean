/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Parts of the statement formulations are adapted from OpenAI's `openai/math`
repository (https://github.com/openai/math), revision
`3344da59991ed94f9ba711217b29c1d760badfa6`:

* `lean/ComparatorChallenges/EgyptianFractions.lean`: prescribed denominator
  occurrence and the pointwise denominator bound.
* `lean/ComparatorChallenges/ShortEgyptianFractions.lean`: existence of an
  expansion of a proper positive rational.

The source's `lean/LICENSE` is the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). The cited Lean files do not name
individual authors or carry a copyright notice. No source proofs are included.
Authors: OpenAI (project attribution in lean/formalization.yaml).
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Fintype.Basic
public import MathlibExt.NumberTheory.ShortEgyptianFractions
public import MathlibExt.NumberTheory.ShortEgyptianFractionsGreedy

@[expose] public section

open scoped BigOperators

namespace EgyptianFraction

/-- **Occurrence of a prescribed denominator in an Egyptian expansion of one.**
For every integer $m\ge2$, some finite strictly increasing tuple of positive integer
denominators has reciprocal sum $1$ and contains $m$.

Source: [*Short Egyptian fractions*, occurrence of an exact denominator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EgyptianFractions.lean#L85-L88). -/
public theorem_wanted exists_expansion_one_with_denominator (m : ℕ) (hm : 2 ≤ m) :
    ∃ k : ℕ, ∃ n : Fin k → ℕ, (∀ i, 1 ≤ n i) ∧ StrictMono n ∧
      (∑ i : Fin k, (1 : ℚ) / n i) = 1 ∧ ∃ i, n i = m

end EgyptianFraction
