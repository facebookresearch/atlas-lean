/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductInteractionAmplitude
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (f : (Fin 2 → Bool) → ℝ) (x : Fin 2 → Bool) :=
  product_interaction_amplitude (fun _ => 1 / 2) (by intro; norm_num) (by simp) 2 f {1} x
