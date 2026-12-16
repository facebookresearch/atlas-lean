/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EdgeTestInfluence

open BooleanCube Finset
open scoped BigOperators

-- A random oracle on one bit still passes the edge test with probability one half.
example : (𝔼 f : (BoolCube 1 → Bool), 𝔼 i : Fin 1, 𝔼 x,
    if f (flipCoord x i) ≠ f x then (1 : ℝ) else 0) = 1/2 := (edge_test_influence (by decide)).2
