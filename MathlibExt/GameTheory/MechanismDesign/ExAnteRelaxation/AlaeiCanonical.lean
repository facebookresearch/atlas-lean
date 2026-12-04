/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiProgram
public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

@[expose] public section

/-! # The Alaei et al. functions are the canonical `R` and `Q`

`AnonymousPricingConstant` defines the canonical `R p = p log (p²/(p²-1))` and the series form
`Q x = -log (1 - x⁻²) - dilog (x⁻²)/2`. This file identifies the proof-internal forms of this
directory with them: `alaeiV = R` and `alaeiDeriv = RDeriv` by definition, and `alaeiQ = Q` on
`(1, ∞)` through `Q_eq_setIntegral`. Consequently `ρ = 1 + R (Q⁻¹ 1)` with the canonical `Q`
(`alaeiRho_eq`), and the upper bound reads `isTriangularAPBound_one_add_R`.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open Set
open MathlibExt.GameTheory.MechanismDesign

theorem alaeiV_eq_R : alaeiV = AnonymousPricingConstant.R := rfl

theorem alaeiDeriv_eq_RDeriv : alaeiDeriv = AnonymousPricingConstant.RDeriv := rfl

theorem alaeiQ_eq_Q {p : ℝ} (hp : 1 < p) : alaeiQ p = AnonymousPricingConstant.Q p := by
  rw [AnonymousPricingConstant.Q_eq_setIntegral hp]
  rfl

/-- The threshold solves the canonical `Q p = 1`, uniquely on `(1, ∞)`. -/
theorem Q_alaeiThreshold : AnonymousPricingConstant.Q alaeiThreshold = 1 := by
  rw [← alaeiQ_eq_Q one_lt_alaeiThreshold, alaeiQ_alaeiThreshold]

theorem eq_alaeiThreshold_of_Q {p : ℝ} (hp : 1 < p) (hQ : AnonymousPricingConstant.Q p = 1) :
    p = alaeiThreshold :=
  eq_alaeiThreshold hp (by rw [alaeiQ_eq_Q hp, hQ])

/-- **`ρ` with the canonical functions.** For the unique `p* > 1` with `Q p* = 1`,
`ρ = 1 + R p*`. -/
theorem alaeiRho_eq {p : ℝ} (hp : 1 < p) (hQ : AnonymousPricingConstant.Q p = 1) :
    alaeiRho = 1 + AnonymousPricingConstant.R p := by
  rw [eq_alaeiThreshold_of_Q hp hQ]; rfl

/-- **Theorem 1.1, upper bound, with the canonical functions.** -/
theorem isTriangularAPBound_one_add_R {p : ℝ} (hp : 1 < p)
    (hQ : AnonymousPricingConstant.Q p = 1) :
    IsTriangularAPBound (1 + AnonymousPricingConstant.R p) :=
  alaeiRho_eq hp hQ ▸ isTriangularAPBound_alaeiRho

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
