/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.PoissonGaltonWatsonHellinger

/-! Checks of the two exact regimes and the absorbing population at zero. -/

@[expose] public section

open PoissonGaltonWatson ProbabilityTheory Real
open scoped NNReal

-- When the population and immigration are both zero, a path starting with one has zero mass.
example (β : ℝ≥0) : pathMass 0 β 1 0 (fun _ => 1) = 0 := by
  simp [pathMass, poissonMeasure_real_singleton]

-- A first generation followed by extinction tests both entries of the transition product.
example (α β : ℝ≥0) : pathMass α β 2 1 ![2, 0] =
    (poissonMeasure (α + β)).real {2} * (poissonMeasure (α + β * 2)).real {0} := by
  simp [pathMass, Fin.tail]

-- With no immigration the additive term drops out, without any criticality restriction.
example (t : Set.Ioo (0 : ℝ) 1) (n : ℕ) : hellinger 0 2 0 1 t n 1 =
    exp (slope ((2 : ℝ) ^ (t : ℝ)) ((t : ℝ) * 2 + (1 - (t : ℝ))) n) := by
  simpa using (hellinger_exact (αA := 0) (αH := 0) (βA := 2) (βH := 1)
    (by norm_num) (by norm_num) (by norm_num) (by simp) t (x := 1) (by decide)).1 n

-- At two generations the immigration contribution contains both a₁ and a₂.
example (t : Set.Ioo (0 : ℝ) 1) :
    let a := slope ((2 : ℝ) ^ (t : ℝ)) ((t : ℝ) * 2 + (1 - (t : ℝ)))
    hellinger 4 2 2 1 t 2 3 = exp (a 2 * 3 + 2 * (a 1 + a 2)) := by
  have h := (hellinger_exact (αA := 4) (βA := 2) (αH := 2) (βH := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) t (x := 3) (by decide)).1 2
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

-- Positive proportional immigration still gives strict decrease across the critical threshold.
example (t : Set.Ioo (0 : ℝ) 1) : StrictAnti (fun n => hellinger 4 2 2 1 t n 3) :=
  (hellinger_exact (by norm_num) (by norm_num) (by norm_num) (by norm_num) t (by decide)).2

end
