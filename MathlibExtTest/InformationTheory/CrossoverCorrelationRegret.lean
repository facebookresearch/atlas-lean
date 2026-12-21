/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CrossoverCorrelationRegret
import Mathlib.Tactic

open InformationTheory Set

-- At squared drift 2/27 the only lottery within 1/27 regret alternates half the time.
example (x y : ℝ) (lx : 0≤x) (ly : 0≤y) (sum : x+y≤1) :
    let A := fun r : ℝ => 2/27-r*(1-r)^2; let G := fun r : ℝ => 8/27+r*(1-r^2)
    (∀ r∈Icc (0:ℝ) 1,x*A r+y*G r-min 0 (min (A r) (G r))≤1/27) ↔ x=1/2 ∧ y=0 := by
  intro A G
  have h := (crossover_correlation_regret (2/27) (by constructor <;> norm_num)).1 x y lx ly sum
  convert h using 1 <;> norm_num [A,G]
