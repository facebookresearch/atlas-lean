/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GranularWalshBinaryDegree
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (f a : Finset (Fin 3) → ℤ)
    (h : ∀ R, (2:ℤ)^1*f R=∑ T,a T*∏ i∈T,if i∈R then (-1:ℤ) else 1) :=
  granular_walsh_binary_degree 1 f a h
