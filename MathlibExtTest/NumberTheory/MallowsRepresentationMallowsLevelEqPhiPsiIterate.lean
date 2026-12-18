/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MallowsRepresentationMallowsLevelEqPhiPsiIterate

/-!
# Tests for Mallows levels from the Stern–Brocot maps

The theorem computes the second level of Mallows' construction from one application of
`ψ_SBT` followed by `φ_SBT`.
-/

namespace MathlibExtTest.NumberTheory.MallowsRepresentationMallowsLevelEqPhiPsiIterate

open MetaMathlibExt

#print axioms mallowsLevel_eq_phi_psi_iterate

example : ([((0, 1), (1, 1))].flatMap sternBrocotPsi).flatMap sternBrocotPhi =
    [(1, 3), (2, 5), (4, 7), (3, 5), (3, 4), (4, 5)] := by
  have h := mallowsLevel_eq_phi_psi_iterate 1
  rw [Function.iterate_one] at h
  rw [← h]
  decide

end MathlibExtTest.NumberTheory.MallowsRepresentationMallowsLevelEqPhiPsiIterate
