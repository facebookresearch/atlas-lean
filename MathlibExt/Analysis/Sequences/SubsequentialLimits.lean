/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Subsequential limits of bounded real sequences

The extremal limits can each be attained by a subsequence with strictly increasing indices.
The index maps for the two limits need not agree.
-/

public section

open Filter Set Topology

namespace Real

/-- **Subsequences attaining the lower and upper limits.** Let $(x_n)_{n\ge0}$ be a real
sequence bounded below and above. There are strictly increasing sequences of natural
indices $(i_k)_{k\ge0}$ and $(j_k)_{k\ge0}$ such that $x_{i_k}\to\liminf_n x_n$
and $x_{j_k}\to\limsup_n x_n$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.3, Theorem 2.3.4, p. 75. -/
theorem exists_subseq_tendsto_liminf_and_limsup {x : ℕ → ℝ}
    (lo : BddBelow (range x)) (hi : BddAbove (range x)) :
    (∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (x ∘ i) atTop (𝓝 (liminf x atTop))) ∧
      ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (x ∘ j) atTop (𝓝 (limsup x atTop)) := by
  have hl : atTop.IsBoundedUnder (· ≥ ·) x := lo.isBoundedUnder_of_range
  have hu : atTop.IsBoundedUnder (· ≤ ·) x := hi.isBoundedUnder_of_range
  exact ⟨(MapClusterPt.liminf hu.isCoboundedUnder_ge hl).tendsto_subseq,
    (MapClusterPt.limsup hl.isCoboundedUnder_le hu).tendsto_subseq⟩

/-- **Bounds on the lower and upper limits of a subsequence.** Suppose $(x_n)_{n\ge0}$
is a real sequence bounded below and above, and $(i_k)_{k\ge0}$ is a strictly increasing
sequence of natural indices. Then
$\liminf_n x_n\le\liminf_k x_{i_k}\le\limsup_k x_{i_k}\le\limsup_n x_n$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.3, Proposition 2.3.6, p. 77. -/
theorem subseq_liminf_limsup_bounds {x : ℕ → ℝ} (lo : BddBelow (range x))
    (hi : BddAbove (range x)) {i : ℕ → ℕ} (hmono : StrictMono i) :
    liminf x atTop ≤ liminf (x ∘ i) atTop ∧
      liminf (x ∘ i) atTop ≤ limsup (x ∘ i) atTop ∧
      limsup (x ∘ i) atTop ≤ limsup x atTop := by
  have hs : range (x ∘ i) ⊆ range x := range_comp_subset_range _ _
  exact ⟨hmono.tendsto_atTop.liminf_le_liminf_comp
      hi.isBoundedUnder_of_range.isCoboundedUnder_ge lo.isBoundedUnder_of_range,
    liminf_le_limsup (hi.mono hs).isBoundedUnder_of_range (lo.mono hs).isBoundedUnder_of_range,
    hmono.tendsto_atTop.limsup_comp_le_limsup
      lo.isBoundedUnder_of_range.isCoboundedUnder_le hi.isBoundedUnder_of_range⟩

/-- **Convergence from uniqueness of subsequential limits.** Let $(x_n)_{n\ge0}$ be a real
sequence bounded below and above, and let $a$ be real. Then $x_n\to a$ if and only if,
for every strictly increasing sequence of natural indices $(i_k)_{k\ge0}$ and every real
number $b$, convergence of $x_{i_k}$ to $b$ implies $b=a$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.3, Proposition 2.3.7, p. 77. -/
theorem tendsto_iff_all_subseq_limits_eq {x : ℕ → ℝ} (lo : BddBelow (range x))
    (hi : BddAbove (range x)) {a : ℝ} :
    Tendsto x atTop (𝓝 a) ↔
      ∀ (i : ℕ → ℕ), StrictMono i → ∀ b, Tendsto (x ∘ i) atTop (𝓝 b) → b = a := by
  constructor
  · intro ha i hmono b hb
    exact tendsto_nhds_unique hb (ha.comp hmono.tendsto_atTop)
  · intro h
    obtain ⟨⟨i, hi', hmin⟩, ⟨j, hj, hmax⟩⟩ := exists_subseq_tendsto_liminf_and_limsup lo hi
    exact tendsto_of_liminf_eq_limsup (h i hi' _ hmin) (h j hj _ hmax)
      hi.isBoundedUnder_of_range lo.isBoundedUnder_of_range

end Real
