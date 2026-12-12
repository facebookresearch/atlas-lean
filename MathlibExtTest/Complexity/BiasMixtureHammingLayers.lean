/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BiasMixtureHammingLayers
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example := bias_mixture_hamming_layers.1 4 2 (by decide)
example := bias_mixture_hamming_layers.2.2.1 4 2 3 (by decide)
