/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomIdentificationNoise

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (h : ∀ x, f x = 1 ∨ f x = -1) (A : ℝ)
    (bound : ∀ (a : Fin n → Fin 2) (z : BoolCube n),
      boolTotalInfluence (fun w : BoolCube 2 => f (cubeMul z (fun i => w (a i)))) ≤ A) :
    (𝔼 x : BoolCube n, ∑ u : BoolCube n,
      (∏ i, if u i then (1/(2:ℝ)) else 1-1/2) *
        (if f (fun i => if u i then !(x i) else x i) ≠ f x then (1:ℝ) else 0)) ≤ A/2 :=
  random_identification_noise f h A bound
