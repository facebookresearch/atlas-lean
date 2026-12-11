/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PositiveEmpiricalProcess.Basic

import MathlibExt.Probability.PositiveEmpiricalProcess.MultisetCover
import MathlibExt.Probability.PositiveEmpiricalProcess.TupleCounts

/-!
# Cheap covers of large scores

The multiset analogue of the Park–Pham theorem on selector processes: the count multisets of
$N$ samples whose score is a large multiple of an upper bound for the expected score admit a
cover of small total cost.
-/

open Finset
open scoped NNReal Nat

namespace MathlibExt.PositiveEmpiricalProcess

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- **Cheap covers of large scores.** Let $\mu$ be a probability vector on a finite type
$\Omega$, $N > 0$, $\Lambda$ a finite set of nonnegative weight functions on $\Omega$ and
$\theta > 0$ with $\sum_{y \in \Omega^N} \prod_j \mu(y_j) \operatorname{score}(\operatorname{count} y)
\le \theta$. Then there is a finite set $\mathcal{G}$ of multisets such that the count multiset
of every $y \in \Omega^N$ with score at least $1024 \theta$ contains a member of $\mathcal{G}$,
and $\sum_{G \in \mathcal{G}} \prod_x (e N \mu(x))^{G(x)} / G(x)! \le 1/2$. -/
public theorem exists_cheap_cover {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    {N : ℕ} (hN : 0 < N) (Λ : Finset (Ω → ℝ≥0)) {θ : ℝ} (hθ : 0 < θ)
    (hE : ∑ y : Fin N → Ω, (∏ j, μ (y j)) * (score Λ (count y) : ℝ) ≤ θ) :
    ∃ 𝒢 : Finset (Ω → ℕ),
      (∀ y : Fin N → Ω, 1024 * θ ≤ score Λ (count y) → ∃ G ∈ 𝒢, G ≤ count y) ∧
      ∑ G ∈ 𝒢, coverCost μ N G ≤ 1 / 2 := by
  sorry

end MathlibExt.PositiveEmpiricalProcess
