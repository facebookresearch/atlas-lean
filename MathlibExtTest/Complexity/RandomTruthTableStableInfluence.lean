/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomTruthTableStableInfluence

open BooleanCube Finset
open scoped BigOperators

-- At zero noise, a random truth table has mean ordinary coordinate influence one half.
example {n : ℕ} (i : Fin n) : (𝔼 F : BoolCube n → Bool,
    ∑ S : Finset (Fin n) with i ∈ S, boolFourierCoeff n (fun x => cubeVal (F x)) S ^ 2) = 1 / 2 := by
  simpa using mean_stable_influence i (δ := 0) ⟨le_rfl,zero_le_one⟩
