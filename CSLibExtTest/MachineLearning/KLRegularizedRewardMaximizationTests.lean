/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.KLRegularizedRewardMaximization

open Cslib.MachineLearning

/-- With `β = 1`, the KL-regularized reward objective of every policy is less than `⊤`. -/
example {X Y : Type} [Fintype X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : PMF X) (r : X × Y → ℝ) (πref π : X → PMF Y) :
    KLRegularizedReward.objective ρ r πref 1 π < ⊤ :=
  (klRegularizedReward ρ r πref 1 one_pos π).2.2.2.2.1

/-- The reference policy charges no response the reference excludes, so its objective is not
`⊥`. -/
example {X Y : Type} [Fintype X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : PMF X) (r : X × Y → ℝ) (πref : X → PMF Y) :
    ⊥ < KLRegularizedReward.objective ρ r πref 1 πref :=
  ((klRegularizedReward ρ r πref 1 one_pos πref).2.2.2.2.2.2.1).2 fun _ _ _ h => h
