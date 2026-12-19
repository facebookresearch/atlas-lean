/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.HybridZoneBlockingOpening
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt

@[expose] public section

open HybridZone Set

-- At the shoulder the aperture disk belongs to the domain, but not its rim.
example : (0 : Space 1) ∈ isthmus 1 1 3 := by
  norm_num [isthmus, transverseRadius]

example : (WithLp.toLp 2 ![(0 : ℝ), 1] : Space 1) ∉ isthmus 1 1 3 := by
  norm_num [isthmus, transverseRadius, Fin.sum_univ_one]

-- The same radius is inside the wider half, with negative signed distance outside the cap.
example : signedCapDistance (isthmus 1 1 4) 2 (WithLp.toLp 2 ![(-3 : ℝ), 0]) = -1 := by
  rw [signedCapDistance_left 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_succ]

-- A flat wall has zero slope correction, so its entire margin is its radius.
example : openingMargin 1 2 3 (fun _ => 1) = 4 := by
  norm_num [openingMargin, (Set.nonempty_Ioi : (Ioi (0 : ℝ)).Nonempty).image_const]
