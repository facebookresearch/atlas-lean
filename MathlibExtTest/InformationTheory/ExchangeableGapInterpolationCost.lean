/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExchangeableGapInterpolationCost
import Mathlib.Tactic

open Finset InformationTheory

-- Two gaps of lengths 2 and 6 cost 4v/3 more than lengths 4 and 4,
-- even though both calendars span eight increments.
example (v : ℝ) (vp : 0<v) : let risk := fun (m j a c : ℝ) =>
      j*v+j^2*c-2*a*(j*v+j*m*c)+a^2*(m*v+m^2*c)
    let cost := fun m : ℕ => ∑ j∈range m,risk m j ((j:ℝ)/m) 0
    cost 2+cost 6-2*cost 4=4*v/3 := by
  intro risk cost
  have law := (exchangeable_gap_interpolation_cost v vp).2.2.1
  have a : cost 2=_ := law 2 (by decide)
  have b : cost 6=_ := law 6 (by decide)
  have c : cost 4=_ := law 4 (by decide)
  rw [a,b,c]; push_cast; ring
