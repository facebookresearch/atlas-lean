/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TiltedTestingFrontier

open InformationTheory Real

-- Normalization suffices on an arbitrary finite alphabet, without a `Nonempty` instance.
example {X : Type*} [Fintype X] (p q : X → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1) :=
  tilted_testing_frontier p q hp hq pn qn

-- A budget strictly between the endpoint costs is permitted, not just the unconstrained endpoint.
example (b : ℝ) (hb : 0 ≤ b) (h : b ≤ ∑ x : Bool, (if x then (1:ℝ)/3 else 2/3) *
    log ((if x then (1:ℝ)/3 else 2/3)/(1/2))) :=
  tilted_testing_frontier (fun _ : Bool => (1:ℝ)/2) (fun x => if x then 1/3 else 2/3)
    (by norm_num) (by intro x; cases x <;> norm_num) (by norm_num) (by norm_num) b hb h
