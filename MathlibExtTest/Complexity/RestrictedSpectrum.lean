/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RestrictedSpectrum

open BooleanCube Finset
open scoped BigOperators

-- Fixing the complementary bits cannot create more nonzero coefficients.
example {n : ℕ} (f : BoolCube n → ℝ) (J : Finset (Fin n)) (z : BoolCube n) :
    (univ.filter fun S => boolFourierCoeff n (fun x => f (fun i => if i ∈ J then x i else z i)) S
      ≠ 0).card ≤
      (univ.filter fun T => boolFourierCoeff n f T ≠ 0).card :=
  (restriction_spectral_complexity f J z).2.2
