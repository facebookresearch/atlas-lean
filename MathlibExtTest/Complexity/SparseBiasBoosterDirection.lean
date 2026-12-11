/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SparseBiasBoosterDirection
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (F : Finset (Fin 2) → ℝ) (rangeF : ∀ s, F s ∈ Set.Icc (0:ℝ) 1) (h : Monotone F) :=
  (sparse_bias_booster_direction (fun _ : Fin 2 => (1/10:ℝ)) (by intro i; norm_num) F rangeF h).2.1
