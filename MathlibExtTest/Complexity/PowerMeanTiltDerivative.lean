/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PowerMeanTiltDerivative
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (x : Fin 2 → ℝ) (pos : ∀ i, 0 < x i) :=
  (power_mean_tilt_derivative (fun _ : Fin 2 => (1/2:ℝ)) x (by norm_num)
    (by norm_num [Fin.sum_univ_two]) pos).1 2 (by norm_num)
