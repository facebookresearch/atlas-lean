/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiniteEntropyTiltIdentity
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (f : Bool → Bool → ℝ) (hf : ∀ i j, 0 ≤ f i j) :=
  (finite_entropy_tilt_identity (fun _ : Bool => (1/2:ℝ)) (by intro; norm_num) (by norm_num)
    (fun _ _ : Bool => (1/2:ℝ)) (by intros; norm_num) (by intro; norm_num) f hf).1
