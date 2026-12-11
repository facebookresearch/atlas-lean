/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
The statement adapts `OAI.ThreeState.TreeClauses.Tree.poisson_reconstructs_above_KS`
(binders and `Reconstructs` conclusion) from https://github.com/openai/math
(copyright holder and project author: OpenAI), licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The cited source file carries no separate copyright notice:
* `lean/ComparatorChallenges/ThreeStateTreeClauses.lean`, lines 96–99.
Pinned revision: 3344da59991ed94f9ba711217b29c1d760badfa6.
Adapted portions only.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.ThreeStateBroadcast

open Filter ProbabilityTheory.ThreeStateBroadcast
open scoped NNReal Topology

namespace WantedExt.Probability

/-- Above the Kesten–Stigum threshold `d * lam ^ 2 > 1` with `-1/2 ≤ lam ≤ 1`
(`Admissible lam`), the finite-depth reconstruction advantage for the three-state symmetric
channel with independent Poisson offspring of mean `d` converges to a strictly positive real
limit. The root is uniform, observations are recursive multisets, and the expected posterior
total-variation advantage averages over the joint tree and spin law, including extinct trees,
without conditioning on survival or a realized tree. Negative correlations down to
`lam = -1/2` are included.

Source: [Three-state tree clauses][clauses], lines 96–99, with the [scope of the
formalization][scope].
Background: Kesten and Stigum, *Additional limit theorems for indecomposable multidimensional
Galton–Watson processes* (1966), [doi:10.1214/aoms/1177699139][ks].

[clauses]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThreeStateTreeClauses.lean#L96-L99
[scope]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/229.md
[ks]: https://doi.org/10.1214/aoms/1177699139 -/
public theorem_wanted threeStatePoisson_reconstruction_above_kestenStigum
    (d : ℝ≥0) (lam : ℝ) (hlam : Admissible lam)
    (hKS : 1 < (d : ℝ) * lam ^ 2) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun h : ℕ ↦ advantage lam hlam (poissonOffspring d) h) atTop (𝓝 L)

end WantedExt.Probability
