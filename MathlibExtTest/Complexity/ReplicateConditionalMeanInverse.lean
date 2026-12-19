/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReplicateConditionalMeanInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Polynomial

example (m n : ℝ) :
    let F : ℝ[X] := C (1/2)*(1+X)
    let G : ℝ[X] := C (1/2)*(1+X^2)
    (X*F.derivative+C m*F)*G≠(X*G.derivative+C n*G)*F := by
  intro F G e
  have id := replicate_conditional_mean_inverse F G G F m n (by norm_num [F]) (by norm_num [G])
    (by intro x px; simp [G]; positivity) (by norm_num [F]) (by norm_num [G])
  have eq := (id.mp ⟨mul_comm _ _,e⟩).1
  have vals := congrArg (Polynomial.eval 2) eq; norm_num [F,G] at vals
