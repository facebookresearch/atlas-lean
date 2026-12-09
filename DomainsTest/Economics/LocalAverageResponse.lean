/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.LocalAverageResponse

/-!
# Tests of the local average response definitions

A structural function that does not depend on the regressor has zero local average response
and zero finite change, and each response unfolds to its defining integral.
-/

open MeasureTheory Domains.Economics.LocalAverageResponse

-- The local average response is the integral of the derivative against the density.
example {n : ℕ} (m f : ℝ → (Fin n → ℝ) → ℝ) (x : ℝ) :
    localAverageResponseAt m f x = ∫ e, deriv (fun t => m t e) x * f x e ∂volume := rfl

-- A structural function that ignores the regressor has zero local average response.
example {n : ℕ} (g : (Fin n → ℝ) → ℝ) (f : ℝ → (Fin n → ℝ) → ℝ) (x : ℝ) :
    localAverageResponseAt (fun _ e => g e) f x = 0 := by
  simp [localAverageResponseAt]

-- It also has zero finite change between any two regressor values.
example {n : ℕ} (g : (Fin n → ℝ) → ℝ) (f : ℝ → (Fin n → ℝ) → ℝ) (x'' x' : ℝ) :
    finiteChangeResponse (fun _ e => g e) f x'' x' = 0 := by
  simp [finiteChangeResponse]

-- The finite change from a value to itself is zero.
example {n : ℕ} (m f : ℝ → (Fin n → ℝ) → ℝ) (x : ℝ) :
    finiteChangeResponse m f x x = 0 := by
  simp [finiteChangeResponse]
