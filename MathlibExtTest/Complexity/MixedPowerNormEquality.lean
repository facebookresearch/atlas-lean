/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MixedPowerNormEquality
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (f : Fin 2 → Fin 2 → ℝ) (hf : ∀ i j, 0 < f i j) :=
  (mixed_power_norm_equality (fun _ => 1/2) (fun _ => 1/2) f (by norm_num) (by norm_num)
    hf (1/2) 2 (by norm_num) (by norm_num)).2
