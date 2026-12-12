/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoisyTestTensorPower
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : (Fin 3 → Bool) → ℝ) :=
  (noisy_test_tensor_power f ⟨2,by norm_num⟩ ⟨4,by norm_num⟩).1 2 (1/2)
