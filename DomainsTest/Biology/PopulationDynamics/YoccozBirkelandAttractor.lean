/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.YoccozBirkelandAttractor

/-! The zero trajectory is compatible at every phase and never enters the positive trap. -/

open YoccozBirkeland Set

example (p : Model) (h : 2 < p.c₀ * p.m₀) (θ : UnitAddCircle) (t : ℝ) :
    p.renewal θ (fun _ => 0) t = 0 ∧ p.zeroState (θ + ↑t) ∉ p.trappingSet :=
  ⟨p.renewal_zero θ t, p.zeroState_not_mem h _⟩
