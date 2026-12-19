/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RoundTripLatticeOffset
import Mathlib.Tactic

open Finset InformationTheory

-- With survival probabilities 1/4 and 1/2 and round-trip delay two, using the
-- midpoint costs 9/49 more than the optimal 4/7 correction.
example : let J := fun i : ℕ => (1-(1/4:ℝ))*(1/4)^i*((1-1/2)*(1/2)^(2-i))
    let R := fun a : ℝ => (∑ i ∈ range 3,J i*((i:ℝ)-a)^2)/(∑ i ∈ range 3,J i)
    R 1=R (4/7)+9/49 := by
  intro J R
  have h := ((round_trip_lattice_offset (1/4) (1/2) (by constructor <;> norm_num)
    (by constructor <;> norm_num) 2).2.2 1).1
  convert h using 1; norm_num [R,J,sum_range_succ]
