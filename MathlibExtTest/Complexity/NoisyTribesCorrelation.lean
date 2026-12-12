/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoisyTribesCorrelation
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example := noisy_tribes_correlation 3 2 ⟨-(1/2), by norm_num, by norm_num⟩
example := noisy_tribes_correlation 0 0 ⟨1, by norm_num, by norm_num⟩
