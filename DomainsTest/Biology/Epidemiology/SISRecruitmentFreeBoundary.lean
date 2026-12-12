/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SISRecruitmentFreeBoundary

/-!
# Tests for the diffusive SIS model with recruitment

The risk function unfolds to its defining formula.
-/

namespace WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted

/-- The risk function unfolds to `(γ + η) / β` pointwise. -/
example (β γ η : ℝ → ℝ) (x : ℝ) :
    riskFunction β γ η x = (γ x + η x) / β x :=
  rfl

end WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted
