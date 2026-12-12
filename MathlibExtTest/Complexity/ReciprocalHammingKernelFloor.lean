/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReciprocalHammingKernelFloor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example (n : ℕ) (x : BoolCube n) :
    (∑ y : BoolCube n,(1:ℝ)/(((univ.filter fun i => x i≠y i).card:ℝ)+1)*cubeChi n univ y)=
      1/((n:ℝ)+1)*cubeChi n univ x := by
  obtain ⟨eigen,full,_,_⟩ := reciprocal_hamming_kernel_floor n
  exact (eigen univ x).trans (congrArg (· *cubeChi n univ x) full)
