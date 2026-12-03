/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.WeightedPermutationAverage

/-!
# Uniform characterization of the weighted four-row permanent average

A probability law on the permutations of `Fin 4` is the uniform law exactly when its
weighted permutation average agrees with the ordinary permanent divided by `24` on every
entrywise-nonnegative `4 × 4` real matrix.
-/

set_option autoImplicit false

@[expose] public section

open MathlibExt.LinearAlgebra.Matrix.WeightedPermutationAverage

namespace MathlibExt.LinearAlgebra.FourRowPermanentWanted

/-- **Uniform characterization of the weighted four-row permanent average.** A probability law
`ν` on the permutations of `Fin 4` is the uniform law if and only if its weighted permutation
average equals the ordinary permanent divided by `24` for every entrywise-nonnegative
`4 × 4` real matrix: the average is `permanent / 24` only for uniform `ν`, with the
universal quantifier over matrices inside the equivalence (agreement on a single matrix
does not suffice).

The law, uniform law and weighted average are the proved definitions in
`MathlibExt.LinearAlgebra.Matrix.WeightedPermutationAverage`, which follows the pinned
source's definitions block.

Source: the ATLAS page "Weighted permutation averages and four-row power means", whose cited
definitions are `lean/ComparatorChallenges/FourRowPermanent.lean`, lines 17–35, in `openai/math`
at `3344da59991ed94f9ba711217b29c1d760badfa6`
(https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FourRowPermanent.lean#L17-L35). -/
theorem_wanted uniform_iff_average_eq_permanent_div :
    ∀ ν : Law, ν = Law.uniform ↔
      ∀ A : Matrix (Fin 4) (Fin 4) ℝ, (∀ i j, 0 ≤ A i j) →
        ν.average A = A.permanent / 24

end MathlibExt.LinearAlgebra.FourRowPermanentWanted
