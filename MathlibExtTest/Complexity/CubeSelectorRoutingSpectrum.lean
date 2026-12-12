/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeSelectorRoutingSpectrum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n m : ℕ} (route : BoolCube n → Fin m) (r : ℝ) :
    let K := fun x z : BoolCube n => ∏ i,(1+r*cubeVal (x i)*cubeVal (z i))/2
    let F := fun x (y : BoolCube m) => cubeVal (y (route x))
    (𝔼 x,𝔼 y,∑ z,∑ v : BoolCube m,K x z*(∏ _i : Fin m,(1:ℝ)/2)*(F x y*F z v))=0 := by
  intro K F; simpa [K,F] using (cube_selector_routing_spectrum route r 0).2
