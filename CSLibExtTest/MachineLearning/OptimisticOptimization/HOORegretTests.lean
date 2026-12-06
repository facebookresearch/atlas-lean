/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.HOORegret
import CSLibExtTest.MachineLearning.OptimisticOptimization.HOOPlaysTests

/-!
# Tests for the regret of HOO

The ancestor of a node at a depth: at depth `0` the root, at the node's own depth the node itself,
and the ancestor of `(2, 3)` at depth `1` is `(1, 1)`. At a larger depth the value is the node's own
index, and the node of that depth with that index is not an ancestor of the node.

On the closed dyadic tree of coverings of `[0, 1]`, which shrinks geometrically for `|x - y|` with
`ν₁ = 2`, `ρ = 1/2` and `ν₂ = 1/2`, with the noisy evaluations whose reward at `x` is `x`
(`f* = 1`): the root is near-optimal; the node `(2, 0)`, of region `[0, 1/4]` and suboptimality
`3/4 ≤ 2 ν₁ ρ^2 = 1`, is near-optimal; its child `(3, 0)`, of region `[0, 1/8]` and suboptimality
`7/8 > 2 ν₁ ρ^3 = 1/2`, is not, so `(3, 0)` is a node that leaves the near-optimal nodes at depth
`3`. All the hypotheses of the regret bound hold, so the near-optimality dimension through packing
numbers of `f(x) = x` exists and, for every `d'` larger than it, one constant bounds the run with
random tie-breaking and every run with given tie-breaking rules.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization

open Set MeasureTheory Cslib.MachineLearning.OptimisticOptimization
  Cslib.MachineLearning.OptimisticOptimization.HOO

/-! ## Ancestors -/

/-- At depth `0`, the ancestor is the root. -/
example (b : Node 2) : (ancestorAt b 0 : ℕ) = 0 := by
  have := (ancestorAt b 0).isLt
  simp only [pow_zero] at this
  omega

/-- At the node's own depth, the ancestor is the node. -/
example (b : Node 2) : ancestorAt b b.1 = b.2 := ancestorAt_self b

/-- At a larger depth, the value is the node's own index. -/
example (b : Node 2) : (ancestorAt b (b.1 + 1) : ℕ) = b.2 := by
  simp [ancestorAt]

/-- At a larger depth, the node with that index is not an ancestor of the node. -/
example (b : Node 2) : ¬ IsDesc ⟨b.1 + 1, ancestorAt b (b.1 + 1)⟩ b := fun h ↦ by
  have hle := (isDescendant_iff_div.1 h).1
  dsimp only at hle
  omega

/-- The ancestor of `(2, 3)` at depth `1` is `(1, 1)`. -/
example : ancestorAt ⟨2, 3⟩ 1 = 1 := by decide

/-! ## Near-optimal nodes and the nodes that leave them -/

/-- The supremum of `f(x) = x` on the region `(3, 0) = [0, 1/8]` is `1/8`. -/
theorem iSup_region_three_zero :
    ⨆ x : closedDyadicTree.region 3 0, meanPayoff identityEvals x = 1 / 8 := by
  let p : Icc (0 : ℝ) 1 := ⟨1 / 8, by norm_num, by norm_num⟩
  have hp : p ∈ closedDyadicTree.region 3 0 := by
    rw [mem_closedDyadicTree_region]
    norm_num [p]
  have hne : Nonempty (closedDyadicTree.region 3 0) := ⟨⟨p, hp⟩⟩
  refine le_antisymm (ciSup_le fun x ↦ ?_) ?_
  · have hx := (mem_closedDyadicTree_region.1 x.2).2
    rw [meanPayoff_identityEvals]
    norm_num at hx
    linarith
  · have hbdd : BddAbove (range fun x : closedDyadicTree.region 3 0 ↦
        meanPayoff identityEvals x) :=
      ⟨1, by rintro _ ⟨x, rfl⟩; exact meanPayoff_le_one _ (x : Icc (0 : ℝ) 1)⟩
    simpa [meanPayoff_identityEvals, p] using le_ciSup hbdd ⟨p, hp⟩

/-- The root is near-optimal. -/
example : (0 : Fin (2 ^ 0)) ∈ closedDyadicTree.nearOptimalNodes identityEvals 2 (1 / 2) 0 :=
  TreeOfCoverings.mem_nearOptimalNodes_zero (by norm_num) _

/-- The node `(2, 0)`, of suboptimality `3/4 ≤ 1`, is near-optimal. -/
theorem two_zero_mem_nearOptimalNodes :
    (0 : Fin (2 ^ 2)) ∈ closedDyadicTree.nearOptimalNodes identityEvals 2 (1 / 2) 2 := by
  rw [TreeOfCoverings.mem_nearOptimalNodes, iSup_region_two_zero, bestMeanPayoff_identityEvals,
    Real.rpow_natCast]
  norm_num

/-- The node `(3, 0)`, of suboptimality `7/8 > 1/2`, is not near-optimal, and its parent `(2, 0)`
is: it leaves the near-optimal nodes at depth `3`. -/
example : (0 : Fin (2 ^ (2 + 1))) ∈ closedDyadicTree.exitNodes identityEvals 2 (1 / 2) 2 := by
  rw [TreeOfCoverings.mem_exitNodes]
  refine ⟨?_, ?_⟩
  · rw [TreeOfCoverings.mem_nearOptimalNodes, show (2 + 1 : ℕ) = 3 from rfl,
      show (0 : Fin (2 ^ (2 + 1))) = (0 : Fin (2 ^ 3)) from rfl, iSup_region_three_zero,
      bestMeanPayoff_identityEvals, Real.rpow_natCast]
    norm_num
  · exact two_zero_mem_nearOptimalNodes

/-! ## All the hypotheses hold -/

/-- All the hypotheses of the regret bound hold on the closed dyadic tree with `f(x) = x`: the
near-optimality dimension exists, and the bound holds, with one constant, for the run with random
tie-breaking and for every run with given tie-breaking rules. -/
example :
    (∃ d, IsPackingNearOptimalityDimension identityEvals closedAbsDist (4 * 2 / (1 / 2)) d) ∧
      ∀ d, IsPackingNearOptimalityDimension identityEvals closedAbsDist (4 * 2 / (1 / 2)) d →
        ∀ d' : ℝ, d < d' → ∃ γ : ℝ,
          (∀ (κ : PointKernels closedDyadicTree) (n : ℕ), 2 ≤ n →
            ∫ p, pseudoRegret identityEvals n p.2
                ∂coinRun closedDyadicTree 2 (1 / 2) κ identityEvals n ≤
              γ * ((n : ℝ) ^ ((d' + 1) / (d' + 2)) * Real.log n ^ (1 / (d' + 2)))) ∧
          ∀ (τ : ℕ → Node 2 → Fin 2) (κ : PointKernels closedDyadicTree)
            (π : Strategy (Icc (0 : ℝ) 1)),
            (∀ t η, π.kernel t η = hoo closedDyadicTree 2 (1 / 2) τ κ t η) → ∀ n : ℕ, 2 ≤ n →
              ∫ η, pseudoRegret identityEvals n η ∂interaction identityEvals π n ≤
                γ * ((n : ℝ) ^ ((d' + 1) / (d' + 2)) * Real.log n ^ (1 / (d' + 2))) :=
  integral_pseudoRegret_coinRun_le (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
    closedDyadicTree_shrinksGeometrically identityEvals_isWeaklyLipschitz

end CSLibExtTest.MachineLearning.OptimisticOptimization
