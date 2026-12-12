/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PerfectParityBatchMoments
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (m : ℕ) (F : Finset (Finset (Fin n))) (hF : ∀ S ∈ F, S.Nonempty) :
    (𝔼 z : Fin m → BoolCube n, if 0 < (F.filter fun S => ∀ j, cubeChi n S (z j) = 1).card
      then (1 : ℝ) else 0) ≤ F.card * (1/2 : ℝ)^m :=
  (perfect_parity_batch_moments m F hF).2.2.1
