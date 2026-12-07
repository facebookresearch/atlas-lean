/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Approximation.PrimalDualSetCover
public import MathlibExt.Geometry.LinearProgramming
public import MathlibExt.Analysis.Convex.LagrangeDuality

/-!
# Primal–dual set cover with linear-programming certificates

The indexed ground set and family use `Fin n` and `Fin m`. The covering minimization
is represented by maximizing its negated objective and negating its constraints.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover

open scoped BigOperators
open MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry

/-- The fractional covering program in maximization form with negated cost: maximize
`-∑ j, weight j * x j` over `x ≥ 0` subject to `-∑ j with i ∈ family j, x j ≤ -1` for each
element `i`. -/
noncomputable def Problem.relaxationProgram {n m : ℕ} (p : Problem (Fin n) (Fin m)) :
    LinearProgram m n where
  c j := -p.weight j
  b _ := -1
  A i j := if i ∈ p.family j then -1 else 0

/-- The covering residual `1 - ∑ j with i ∈ family j, x j` of element `i`; the covering
constraint of `i` asks that it be nonpositive. -/
noncomputable def Problem.coveringConstraints {n m : ℕ}
    (p : Problem (Fin n) (Fin m)) (i : Fin n) (x : Fin m → ℝ) : ℝ :=
  1 - ∑ j with i ∈ p.family j, x j

/-- For a dual-feasible `y` (nonnegative prices whose load on each set is at most its weight),
if the Lagrange dual function at `y` equals the sum of its prices and the Lagrange primal value
equals the fractional optimum, then the sum of those prices is at most the fractional optimum. -/
theorem Problem.dualValue_le_relaxationValue_of_lagrange {n m : ℕ}
    (p : Problem (Fin n) (Fin m)) (y : Fin n → ℝ) (hy : p.DualFeasible y)
    (hdual : MathlibExt.Analysis.Convex.LagrangeDuality.dualFunction
      {x : Fin m → ℝ | 0 ≤ x} (fun x => -p.relaxationProgram.objective x)
      p.coveringConstraints y = (Problem.dualValue y : EReal))
    (hprimal : MathlibExt.Analysis.Convex.LagrangeDuality.primalValue
      {x : Fin m → ℝ | 0 ≤ x} (fun x => -p.relaxationProgram.objective x)
      p.coveringConstraints = (p.relaxationValue : EReal)) :
    Problem.dualValue y ≤ p.relaxationValue := by
  apply EReal.coe_le_coe_iff.mp
  rw [← hdual, ← hprimal]
  exact (le_iSup₂_of_le y hy.1 le_rfl).trans
    (MathlibExt.Analysis.Convex.LagrangeDuality.dualValue_le_primalValue _ _ _)

/-- **Primal–dual frequency guarantee for weighted set cover.** For `n ≥ 1`, a
covering indexed family and nonnegative weights, the fractional program agrees with the
set-cover model, its Lagrange primal value is the fractional optimum, and at every dual-feasible
multiplier its Lagrange dual function is the sum of the prices. Every run starts with the empty
selection and zero dual vector, chooses any uncovered element and any containing
minimum-slack set, raises that coordinate by the slack, and selects the set.
Ties and zero-slack steps are allowed. All reachable dual vectors are feasible,
selected sets stay tight, and unfinished runs can continue. Every run takes at
most `n` steps; a completed run exists and every completed run costs at most the
frequency times the dual objective, the fractional optimum, and the integral
optimum. No LP solver is part of the run relation.

The Lagrange-value identities let
`Problem.dualValue_le_relaxationValue_of_lagrange` apply the prerequisite weak
duality theorem to the middle bound. Distinct indices may name identical sets.

Sources: Williamson and Shmoys, *The Design of Approximation Algorithms* (2011),
§§1.4–1.5 and §7.1, Algorithm 7.1 and Theorem 7.1; Bar-Yehuda and Even,
“A linear-time approximation algorithm for the weighted vertex cover problem”,
*Journal of Algorithms* 2 (1981), 198–203. -/
theorem_wanted Problem.primalDual_lp_guarantee {n m : ℕ} (hn : 0 < n)
    (p : Problem (Fin n) (Fin m))
    (hcover : ∀ i, ∃ j, i ∈ p.family j) (hw : ∀ j, 0 ≤ p.weight j) :
    let D : Set (Fin m → ℝ) := {x | 0 ≤ x}
    let objective : (Fin m → ℝ) → ℝ := fun x => -p.relaxationProgram.objective x
    (∀ x, x ∈ p.relaxationProgram.feasible ↔ p.FractionalCover x) ∧
    (∀ x, objective x = ∑ j, p.weight j * x j) ∧
    (MathlibExt.Analysis.Convex.LagrangeDuality.primalValue D objective
      p.coveringConstraints = (p.relaxationValue : EReal)) ∧
    (∀ y, p.DualFeasible y →
      MathlibExt.Analysis.Convex.LagrangeDuality.dualFunction D objective
        p.coveringConstraints y = (Problem.dualValue y : EReal)) ∧
    (∃ k s, p.Run k s ∧ p.Covers s.chosen) ∧
    ∀ k s, p.Run k s →
      k ≤ n ∧ p.DualFeasible s.dual ∧
      (∀ j ∈ s.chosen, p.slack s.dual j = 0) ∧
      (¬p.Covers s.chosen → ∃ t, p.Step s t ∧ p.Run (k + 1) t) ∧
      (p.Covers s.chosen →
        p.cost s.chosen ≤ (p.frequency : ℝ) * Problem.dualValue s.dual ∧
        (p.frequency : ℝ) * Problem.dualValue s.dual ≤
          (p.frequency : ℝ) * p.relaxationValue ∧
        (p.frequency : ℝ) * p.relaxationValue ≤ (p.frequency : ℝ) * p.optimum)

end Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover
