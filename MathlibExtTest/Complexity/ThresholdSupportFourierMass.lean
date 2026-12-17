/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThresholdSupportFourierMass

open BooleanCube Finset
open scoped BigOperators

-- A singleton support exhibits the necessity of a Fourier coefficient of magnitude at least one.
example {n : ℕ} (p : BoolCube n → ℝ) (S : Finset (Fin n)) (nz : ∃ x, p x ≠ 0)
    (h : ∀ T ≠ S, boolFourierCoeff n p T = 0) :
    1 ≤ |boolFourierCoeff n (fun x => if 0 ≤ p x then (1 : ℝ) else -1) S| := by
  simpa using threshold_support_mass p {S} nz (by simpa using h)
