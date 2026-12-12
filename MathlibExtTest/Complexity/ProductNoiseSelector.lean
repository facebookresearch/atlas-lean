/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductNoiseSelector
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (π : Fin 2 → Bool → ℝ) (h : ∀ i a, 0 ≤ π i a) (m : ∀ i, ∑ a, π i a = 1)
    (u v : Fin 2 → Bool) (w : Fin 2 → Bool → ℝ) (t : ℝ) :=
  (product_noise_selector 2 π h m (fun _ => 0) (by intro i; constructor <;> norm_num)).2 u v w t
