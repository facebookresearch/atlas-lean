/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticFourCycleLiftsAtThirtyOne

import Mathlib

open MetaMathlibExt

example : ∃ f : Fin 961 → ℕ, ((List.finRange 961).map f).sum = 1240 :=
  ⟨_, quadratic_four_cycle_lifts_at_thirty_one.2.2.2.2⟩
