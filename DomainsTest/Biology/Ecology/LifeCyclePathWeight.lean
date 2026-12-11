/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.LifeCyclePathWeight

/-! # Tests for Domains.Biology.Ecology.LifeCyclePathWeight -/

namespace DomainsTest.Biology.Ecology.LifeCyclePathWeight

open WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted

/-- A path that is absorbed at once weighs the death probability of its starting stage. -/
example (U : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) : pathWeight U j [] = 1 - ∑ i, U i j := rfl

/-- One living step multiplies by the transition entry, then absorbs. -/
example (U : Matrix (Fin 2) (Fin 2) ℝ) (j x : Fin 2) :
    pathWeight U j [x] = U x j * (1 - ∑ i, U i x) := rfl

end DomainsTest.Biology.Ecology.LifeCyclePathWeight
