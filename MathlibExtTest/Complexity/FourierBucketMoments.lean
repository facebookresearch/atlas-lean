/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourierBucketMoments

open BooleanCube Finset
open scoped BigOperators

-- If the fixed block is empty, there is a single restriction and its coefficient is unchanged.
example {m : ℕ} (f : BoolCube m → ℝ) (S : Finset (Fin m)) :
    (𝔼 _z : BoolCube 0, boolFourierCoeff m f S) = 𝔼 x, f x * cubeChi m S x := by
  simpa using (restriction_coefficient_moments (fun x (_ : BoolCube 0) => f x) S).1
