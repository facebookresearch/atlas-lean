/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.EarthScience.SpatialSemivariogram
import Mathlib.Tactic.NormNum

/-! Regression tests for a missing bin versus a measured zero semivariance. -/

namespace DomainsTest.EarthScience.SpatialSemivariogram

open Domains.EarthScience.SpatialSemivariogram

example : binEstimate (![5, 5] : Fin 2 → ℝ) ∅ = none := by
  simp [binEstimate]

example : binEstimate (![5, 5] : Fin 2 → ℝ) {⟨(0, 1), by decide⟩} = some 0 := by
  norm_num [binEstimate]

end DomainsTest.EarthScience.SpatialSemivariogram
