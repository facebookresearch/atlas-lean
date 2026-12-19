/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianSignWalshEnergyLaw
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Real

example {n : ℕ} (a : Finset (Fin n) → ℝ) (unit : (∑ S, a S^2) = 1) (T : Finset (Fin n)) :
    0 ≤ 𝔼 x, ((1-2*arccos (∑ S,a S^2*cubeChi n S x)/π)*cubeChi n T x) := by
  simpa only [boolFourierCoeff_eq_expect] using (gaussian_sign_walsh_energy_law a unit T).2
