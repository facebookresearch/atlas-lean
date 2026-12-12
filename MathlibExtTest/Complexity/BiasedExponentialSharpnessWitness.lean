/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BiasedExponentialSharpnessWitness
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example := (biased_exponential_sharpness_witness (u := 1) (p := 3/2) (by norm_num)
  ⟨by norm_num,by norm_num⟩).2.2.2.2 1
