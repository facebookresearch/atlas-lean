/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EdgeTransitStationaryLift
import Mathlib.Tactic

/-! # Stationary laws with edge-dependent transit times

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, directed multigraph walks and transition matrices, pp. 35–37. Vadhan gives the finite walk transition model. The split-edge phase balances, stationary lift and inverse normalization are proved here. -/

open MathlibExt.Probability.EdgeTransitStationaryLift
namespace EdgeTransitStationaryLiftTest
-- One private phase on a unit self-transition has the same mass as the vertex.
example : balanced (fun _ _ : Unit ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1/2) (fun _ _ _ ↦ 1/2) := by
  constructor
  · intro i j k hk; change k < 1 at hk
    have : k=0 := by omega
    simp [this]
  · simp
end EdgeTransitStationaryLiftTest
