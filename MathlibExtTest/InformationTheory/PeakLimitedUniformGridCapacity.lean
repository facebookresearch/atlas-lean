/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PeakLimitedUniformGridCapacity
import Mathlib.Tactic

open Real Finset InformationTheory

-- Input support {0,1,2}, noise width five: achieving (2/5) log 2 excludes
-- the middle symbol even though it is a permitted channel input.
example (p : ℕ → ℝ) (mass : ∑ i ∈ range 3,p i=1) :
    let W := fun y : ℕ => (∑ i ∈ range 3,if i ≤ y ∧ y < i+5 then p i else 0)/5
    (∑ r ∈ range 5,(negMulLog (W r)+negMulLog (W (r+5))))-log 5=2*log 2/5 → p 1=0 := by
  intro W best
  have h := peak_limited_uniform_grid_capacity 2 5 (by decide) (by decide) p mass
  have e := h.2.2.2.mp best 1 (by decide); norm_num at e; exact e
