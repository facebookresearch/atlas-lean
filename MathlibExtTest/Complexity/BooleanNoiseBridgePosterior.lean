/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BooleanNoiseBridgePosterior
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (r s : ℝ) (hr : |r| < 1) (hs : |s| < 1) (x y : BoolCube n) (j : Fin n) :
    let K := fun (t : ℝ) (u v : BoolCube n) => ∏ i, (1+t*cubeVal (u i)*cubeVal (v i))/2
    (∑ z, K r x z*K s z y/K (r*s) x y*cubeVal (z j)) =
      (r*cubeVal (x j)+s*cubeVal (y j))/(1+r*s*cubeVal (x j)*cubeVal (y j)) := by
  simpa using (boolean_noise_bridge_posterior r s hr hs x y).2.2.2 {j}
