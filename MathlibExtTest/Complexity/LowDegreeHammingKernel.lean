/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LowDegreeHammingKernel

open BooleanCube Finset
open scoped BigOperators

open MathlibExt.InformationTheory

-- At degree zero, the kernel has just its constant term.
example {n : ℕ} {I : Type*} [Fintype I] (x : I → BoolCube n) (label : I → ℝ) (y : BoolCube n) :
    (∑ S : Finset (Fin n) with S.card ≤ 0, (𝔼 i, label i * cubeChi n S (x i)) * cubeChi n S y) =
      𝔼 i, label i * (((binaryKrawtchouk n 0).eval
        ((univ.filter (fun j : Fin n => x i j ≠ y j)).card : ℚ) : ℚ) : ℝ) := by
  simpa using empirical_score_hamming_kernel (d := 0) x label y
