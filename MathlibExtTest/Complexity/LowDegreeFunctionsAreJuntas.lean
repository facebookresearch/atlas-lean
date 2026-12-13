/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LowDegreeFunctionsAreJuntas

open BooleanCube Finset
open scoped BigOperators

-- A degree-two Boolean function is completely determined by at most four coordinates.
example {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (d : MultilinearDegreeLE n f 2) : ∃ J : Finset (Fin n), J.card ≤ 4 ∧
      ∀ x y : BoolCube n, (∀ i ∈ J, x i = y i) → f x = f y := low_degree_junta f hf d
