/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticMultiplierFibersAtThreeFivePowerPrecisions

import Mathlib

open MetaMathlibExt

example : ∃ a : ℕ, a = 1875 :=
  ⟨_, quadratic_multiplier_fibers_at_three_five_power_precisions.2.1
    (2 : Fin 3) (0 : Fin 4) (by decide)⟩
