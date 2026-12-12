/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RelevantCoordinateLearning

open BooleanCube Finset
open scoped BigOperators

-- Every fixed pattern can be sampled with positive probability.
example {n : ℕ} (J : Finset (Fin n)) (z : BoolCube n) :
    0 < ((univ.filter fun x : BoolCube n => ∀ i ∈ J, x i = z i).card : ℝ)/2^n := by
  rw [(restriction_example_probability J z).1]; positivity

-- A zero-depth learner looks at one label and returns it on all inputs.
example {n : ℕ} (h : BoolCube n → Bool) (pick : (BoolCube n → Bool) → Unit → Fin n)
    (a : BoolCube n) : learnBySplitting pick 0 h a = fun _ => h a := rfl
