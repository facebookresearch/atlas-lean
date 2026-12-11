/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SelfishRouting
import Mathlib.Tactic.Linarith

public section

namespace MathlibExt.GameTheory.SelfishRouting.RoutingInstance

open Finset

/-- **Equilibrium is optimal for linear latencies with zero intercept.**
Consider a routing instance with finitely many edges, paths and commodities. Suppose that on each
edge $e$ the latency at load $x\ge 0$ is $\ell_e(x)=a_e x$, with $a_e\ge 0$. A feasible Wardrop
flow has no greater total latency than any feasible flow serving the same commodity demands.
This includes zero optimal cost: no ratio of two costs is taken.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §8.1.2, Remark 8.1.9, p. 153, for one unit of a single
commodity; the comparison for arbitrary common multicommodity demands is proved here. -/
theorem IsWardrop.cost_le_of_zero_intercepts {E ι P : Type*} [Fintype E] [Fintype P]
    [Finite ι] [DecidableEq ι] [DecidableEq E] {N : RoutingInstance E ι P} {r : ι → ℝ}
    {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) (hlat : ∀ e x, 0 ≤ x → N.latency e x = a e * x)
    {f g : P → ℝ} (hw : N.IsWardrop f) (hf : N.IsFeasible r f) (hg : N.IsFeasible r g) :
    N.cost f ≤ N.cost g := by
  have hvi := hw.cost_le_sum_latency_mul_edgeFlow hf hg
  have hsum : 2 * (∑ e, N.latency e (N.edgeFlow f e) * N.edgeFlow g e) ≤ N.cost f + N.cost g := by
    simp only [cost, ← sum_add_distrib, mul_sum]
    apply sum_le_sum; intro e _
    rw [hlat e _ (edgeFlow_nonneg hf.1 e), hlat e _ (edgeFlow_nonneg hg.1 e)]
    nlinarith [mul_nonneg (ha e) (sq_nonneg (N.edgeFlow f e - N.edgeFlow g e))]
  linarith

end MathlibExt.GameTheory.SelfishRouting.RoutingInstance
