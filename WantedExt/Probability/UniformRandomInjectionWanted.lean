/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.UniformRandomInjection

/-!
# Without-replacement bounds for uniform random injections

The common-target bound for sampling a finite type without replacement.
-/

public section

namespace MathlibExt.Probability.UniformRandomInjection

open scoped ENNReal

/-- For finite types `T` and `α` with `1 ≤ |T| ≤ |α|`, the probability that every
coordinate of a uniform injection `T ↪ α` belongs to a target finset `Q` is at most
`(|Q| / |α|)^|T|`. Embedding nonemptiness expresses `|T| ≤ |α|`, and finsets
represent arbitrary subsets of the finite ambient type.

Source: M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul and M. Liu,
*On the Optimal Time/Space Tradeoff for Hash Tables*, STOC 2022,
arXiv:2111.00602v2, §5.3, p. 35.

The more general result, allowing an empty domain, is proved by
`PMF.toOuterMeasure_uniformFintype_embedding_le_pow`. -/
theorem_wanted all_mem_le_pow
    {T α : Type*} [Fintype T] [Fintype α] [Nonempty (T ↪ α)]
    (hT : 1 ≤ Fintype.card T) (Q : Finset α) :
    (PMF.uniformFintype (T ↪ α)).toOuterMeasure {e | ∀ i, e i ∈ Q} ≤
      ((Q.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞)) ^ Fintype.card T

end MathlibExt.Probability.UniformRandomInjection
