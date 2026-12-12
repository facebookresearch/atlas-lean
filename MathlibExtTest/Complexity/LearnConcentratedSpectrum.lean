/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LearnConcentratedSpectrum

open BooleanCube Finset
open scoped BigOperators

-- With no omitted weight the same guarantee applies to the full frequency family.
example {n m : ℕ} (hm : 0 < m) (f : BoolCube n → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1)
    {ε : ℝ} (hp : 0 < ε) (count : 20 * ((univ : Finset (Finset (Fin n))).card : ℝ) ≤ m * ε) :
    (𝔼 s : (Fin m → BoolCube n), if ε < boolDist f (fun x => if 0 ≤ ∑ S : Finset (Fin n),
      (𝔼 j, f (s j) * cubeChi n S (s j)) * cubeChi n S x then 1 else -1) then (1:ℝ) else 0) ≤
        1/10 := learn_concentrated_spectrum hm univ f sign hp (by simpa using half_pos hp |>.le) count
