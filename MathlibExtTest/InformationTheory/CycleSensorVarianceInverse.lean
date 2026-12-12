/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CycleSensorVarianceInverse
import Mathlib.Tactic

open Finset InformationTheory

-- Three sensors: the first variance is uniquely (d₀−d₁+d₂)/2.
example (v d : ℕ → ℝ) (wrap : v 3=v 0) (edge : ∀ i<3, v i+v (i+1)=d i)
    (pos : ∀ i≤3, 0≤v i) : v 0=(d 0-d 1+d 2)/2 := by
  have inv := (cycle_sensor_variance_inverse 3 d).2.1 v ⟨wrap,edge,pos⟩ 3 le_rfl
  norm_num [sum_range_succ] at inv
  linarith only [inv,wrap]
