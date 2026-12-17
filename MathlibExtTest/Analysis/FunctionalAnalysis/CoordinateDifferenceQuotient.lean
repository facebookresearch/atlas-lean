/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.CoordinateDifferenceQuotient
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp

/-!
# Tests for the coordinate difference quotients on an open set

* On $\mathbb{R}^2$, with $V$ the open unit ball and the step $h = 7$, larger than $V$ itself, the
  linear function $u(x) = 3x_0 + 5x_1$ has $D^h u(x) = (3, 5)$ at every $x \in V$: on the whole
  space every step $h \ne 0$ is allowed.
* With $\Omega$ the open ball of radius $2$, $V$ the open unit ball and the step $h = 1/2$, below
  $\operatorname{dist}(V, \partial\Omega) = 1$, the function $u(x) = x_0^2$ has
  $D^h_0 u(x) = 2x_0 + 1/2$ and $D^h_1 u(x) = 0$.
-/

open MeasureTheory Metric
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted
open MathlibExt.Analysis.FunctionalAnalysis.CoordinateDifferenceQuotient

namespace MathlibExtTest.Analysis.FunctionalAnalysis.CoordinateDifferenceQuotient

private theorem integrableOn_of_continuous {n : ℕ} {u : Rn n → ℝ} (hu : Continuous u)
    (Ω : Set (Rn n)) : ∀ K ⊆ Ω, IsCompact K → IntegrableOn u K :=
  fun _ _ hK => hu.continuousOn.integrableOn_compact hK

private theorem isCompact_closure_ball (n : ℕ) (r : ℝ) (hr : r ≠ 0) :
    IsCompact (closure (ball (0 : Rn n) r)) := by
  rw [closure_ball 0 hr]
  exact isCompact_closedBall 0 r

/-- The linear function `u(x) = 3 x₀ + 5 x₁` on `ℝ²`. -/
private noncomputable def lin : Rn 2 → ℝ := fun x => 3 * x 0 + 5 * x 1

private theorem continuous_lin : Continuous lin := by
  unfold lin
  fun_prop

/-- On the whole space every step `h ≠ 0` is allowed: with `h = 7`, the linear function
`3 x₀ + 5 x₁` has the difference quotients `(3, 5)`. -/
example (x : ball (0 : Rn 2) 1) :
    coordDiffQuotient 2 Set.univ isOpen_univ lin (integrableOn_of_continuous continuous_lin _)
        (ball 0 1) isOpen_ball (isCompact_closure_ball 2 1 one_ne_zero) (Set.subset_univ _) 7
        (by norm_num) (stepBound_univ 2 _ 7) x =
      WithLp.toLp 2 ![3, 5] := by
  ext j
  rw [coordDiffQuotient_apply]
  fin_cases j <;> simp [lin] <;> ring

-- The distance from the open unit ball to the sphere of radius `2` is at least `1`.
private theorem stepBound_ball : ENNReal.ofReal |(1 / 2 : ℝ)| <
    ⨅ y ∈ ball (0 : Rn 2) 1, Metric.infEDist y (frontier (ball (0 : Rn 2) 2)) := by
  rw [frontier_ball (0 : Rn 2) two_ne_zero]
  refine lt_of_lt_of_le (b := 1) ?_ (le_iInf₂ fun y hy => Metric.le_infEDist.2 fun z hz => ?_)
  · rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num [abs_of_pos])
  · rw [mem_ball_zero_iff] at hy
    rw [mem_sphere_zero_iff_norm] at hz
    rw [edist_dist, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, norm_sub_rev]
    linarith [norm_sub_norm_le z y]

/-- The function `u(x) = x₀²` on `ℝ²`. -/
private noncomputable def sq0 : Rn 2 → ℝ := fun x => x 0 ^ 2

private theorem continuous_sq0 : Continuous sq0 := by
  unfold sq0
  fun_prop

private theorem closure_ball_subset : closure (ball (0 : Rn 2) 1) ⊆ ball 0 2 := by
  rw [closure_ball 0 one_ne_zero]
  exact closedBall_subset_ball one_lt_two

/-- With a boundary at distance `1` and the step `h = 1 / 2`, the function `x₀²` has the
difference quotients `D_0 = 2 x₀ + 1 / 2` and `D_1 = 0`. -/
example (x : ball (0 : Rn 2) 1) :
    coordDiffQuotient 2 (ball 0 2) isOpen_ball sq0 (integrableOn_of_continuous continuous_sq0 _)
        (ball 0 1) isOpen_ball (isCompact_closure_ball 2 1 one_ne_zero) closure_ball_subset
        (1 / 2) (by norm_num) stepBound_ball x =
      WithLp.toLp 2 ![2 * (x : Rn 2) 0 + 1 / 2, 0] := by
  ext j
  rw [coordDiffQuotient_apply]
  fin_cases j
  · simp [sq0]
    ring
  · simp [sq0]

end MathlibExtTest.Analysis.FunctionalAnalysis.CoordinateDifferenceQuotient
