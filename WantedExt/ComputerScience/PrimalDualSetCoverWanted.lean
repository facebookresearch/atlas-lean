/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Approximation.PrimalDualSetCover

/-!
# Frequency bound for primal–dual weighted set cover

The run relation uses minimum slack, not ratio-greedy selection. The guarantee is uniform
in all choices of uncovered element and slack-minimizing set.
-/

namespace Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover

/-- **Frequency approximation for weighted set cover.** For a finite nonempty covered
universe and nonnegative weights, reachable dual vectors remain feasible, each selected
set stays tight, and every unfinished run can continue in at most the universe's total
number of iterations. Every complete run has cost bounded by the frequency times its
dual objective, hence by the frequency times the relaxation value and the integral optimum.

Williamson and Shmoys, *The Design of Approximation Algorithms* (2011), §7.1,
Algorithm 7.1 and Theorem 7.1. -/
public theorem_wanted Problem.primalDual_guarantee
    {E J : Type*} [Fintype E] [Nonempty E] [Fintype J] [DecidableEq E] [DecidableEq J]
    (p : Problem E J) (hcover : ∀ i, ∃ j, i ∈ p.family j) (hw : ∀ j, 0 ≤ p.weight j) :
    (∃ k s, p.Run k s ∧ p.Covers s.chosen) ∧
    ∀ k s, p.Run k s →
      k ≤ Fintype.card E ∧ p.DualFeasible s.dual ∧
      (∀ j ∈ s.chosen, p.slack s.dual j = 0) ∧
      (¬p.Covers s.chosen → ∃ t, p.Step s t) ∧
      (p.Covers s.chosen →
        p.cost s.chosen ≤ (p.frequency : ℝ) * Problem.dualValue s.dual ∧
        (p.frequency : ℝ) * Problem.dualValue s.dual ≤ (p.frequency : ℝ) * p.relaxationValue ∧
        (p.frequency : ℝ) * p.relaxationValue ≤ (p.frequency : ℝ) * p.optimum)

end Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover
