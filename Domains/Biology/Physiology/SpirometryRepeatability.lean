/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Multiset.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Within-session repeatability of forced expiratory volumes

The 2019 ATS/ERS repeatability criterion compares the largest two acceptable readings of one
quantity, FEV₁ or FVC, in one testing set (`MeetsRepeatability`).

Source: B. L. Graham et al., "Standardization of Spirometry 2019 Update", American Journal of
Respiratory and Critical Care Medicine 200 (2019), e70–e88, Table 7 and "Between-Maneuver
Evaluation", https://doi.org/10.1164/rccm.201908-1590ST.
-/

@[expose] public section

namespace MathlibExt.Biology.Physiology.Spirometry

/-- Within-session repeatability under the 2019 ATS/ERS criterion. For one quantity, FEV₁ or
FVC, in one pre- or post-bronchodilator testing set, let `readings` be its acceptable readings in
liters, with ties from different maneuvers retained, and `age` the subject's age in years. The
quantity meets repeatability when there are at least two readings and the largest `x₁` and second
largest `x₂` satisfy `x₁ - x₂ ≤ 0.150` for age over 6 years, and
`x₁ - x₂ ≤ max 0.100 (0.10 * x₁)` for age 6 years or younger. Equality meets the criterion; a
single reading does not establish repeatability. The criterion concerns the consistency of the
measurements, not whether lung function is normal, and does not replace the acceptability or
session-quality criteria.

Source: B. L. Graham et al., "Standardization of Spirometry 2019 Update", American Journal of
Respiratory and Critical Care Medicine 200 (2019), e70–e88, Table 7 (repeatability row,
applied to acceptable values) and "Between-Maneuver Evaluation" (age-specific tolerances),
https://doi.org/10.1164/rccm.201908-1590ST. -/
def MeetsRepeatability (readings : Multiset ℝ) (age : ℝ) : Prop :=
  ∃ (x₁ x₂ : ℝ) (rest : Multiset ℝ), readings = x₁ ::ₘ x₂ ::ₘ rest ∧ x₂ ≤ x₁ ∧
    (∀ y ∈ rest, y ≤ x₂) ∧
    x₁ - x₂ ≤ if 6 < age then 0.150 else max 0.100 (0.10 * x₁)

end MathlibExt.Biology.Physiology.Spirometry
