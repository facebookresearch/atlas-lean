/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.PoissonTypeDegreeDistributions

/-! # Tests for Poisson-type degree distributions -/

namespace DomainsTest.Biology.Epidemiology.PoissonTypeDegreeDistributions

open MeasureTheory MathlibExt.Probability WantedExt.Biology.PoissonTypeDegreeDistributionsWanted

-- The point mass at degree `0` has the constant PGF `1`, so it satisfies `ψ' = 0 · ψ^κ`.
example (κ : ℝ) : PoissonType (Measure.dirac (0 : ℕ)) 0 κ := by
  have h : pgf id (Measure.dirac (0 : ℕ)) = fun _ => 1 := by
    funext s
    simp [pgf]
  intro u _
  rw [h, zero_mul]
  exact hasDerivWithinAt_const u _ 1

end DomainsTest.Biology.Epidemiology.PoissonTypeDegreeDistributions
