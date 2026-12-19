/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Cardinality

/-!
# Uncountability of intervals containing distinct points

An interval of `ℝ`, that is an order-connected set (`Set.OrdConnected`), containing two distinct
points contains the closed interval between them (`Set.OrdConnected.out`), which is uncountable
(`Cardinal.Real.Icc_countable_iff`).

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Uncountability of intervals containing distinct points.** An interval $I \subseteq \mathbb R$
is uncountable if it contains two distinct points.

Here an interval is an order-connected set: it contains every point between two of its points.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
public theorem not_countable_of_ordConnected_of_ne {I : Set ℝ} (hI : I.OrdConnected) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) : ¬ I.Countable := by
  intro hc
  rcases hab.lt_or_gt with h | h
  · exact (not_le.mpr h) (Cardinal.Real.Icc_countable_iff.mp (hc.mono (hI.out ha hb)))
  · exact (not_le.mpr h) (Cardinal.Real.Icc_countable_iff.mp (hc.mono (hI.out hb ha)))

end

end MetaMathlibExt
