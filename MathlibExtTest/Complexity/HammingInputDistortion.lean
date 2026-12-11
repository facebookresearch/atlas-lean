/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HammingInputDistortion
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example := (hamming_input_distortion 4 (by decide) 2).mpr (by rw [Real.sqrt_le_iff]; norm_num)
