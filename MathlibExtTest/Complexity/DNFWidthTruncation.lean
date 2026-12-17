/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DNFWidthTruncation

open BooleanCube Finset
open scoped BigOperators

-- A single two-literal term on two bits is deleted at width one and has error at most 1/4.
example (b : BoolCube 2) : (𝔼 x : BoolCube 2, if ∀ i, x i = b i then (1 : ℝ) else 0) ≤
    1 / 2 ^ (1+1) := by
  have h := dnf_truncation_error (s := 1) (fun _ => (univ : Finset (Fin 2))) (fun _ => b) 1
  simpa using h
