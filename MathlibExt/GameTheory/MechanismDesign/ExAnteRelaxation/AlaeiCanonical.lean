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
`Q x = -log (1 - x⁻²) - li2PowerSeries (x⁻²)/2`. `AlaeiFunctions` uses `R` and its derivative
formula `RDeriv` directly as the source's `V` and `V'`; its capacity `alaeiQ`, an integral, equals
`Q` on `(1, ∞)` (`alaeiQ_eq_Q`) but not at `1`, where the integral is `0` and the series `-π²/12`.
Consequently `ρ = 1 + R (Q⁻¹ 1)` with the canonical `Q` (`alaeiRho_eq`), and the upper bound
reads `isTriangularAPBound_one_add_R`. The functions are shared; the constants are not: `ρ` is
defined by a different expression from `AnonymousPricingConstant.cStar`, which uses the same `Q`.
The numerical evaluation reported by Alaei et al. is not an equality used here.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open Set
open MathlibExt.GameTheory.MechanismDesign

/-- **The threshold solves the canonical equation.**
`AnonymousPricingConstant.Q alaeiThreshold = 1`. That no other point of `(1, ∞)` does is
`eq_alaeiThreshold_of_Q`. -/
theorem Q_alaeiThreshold : AnonymousPricingConstant.Q alaeiThreshold = 1 := by
  rw [← alaeiQ_eq_Q one_lt_alaeiThreshold, alaeiQ_alaeiThreshold]

/-- **Uniqueness of the threshold on `(1, ∞)`.** If a real `p > 1` satisfies
`AnonymousPricingConstant.Q p = 1`, then `p = alaeiThreshold`. Outside `(1, ∞)` the series `Q`
need not agree with the real-valued integral `alaeiQ`; they agree for `p > 1` (`alaeiQ_eq_Q`). -/
theorem eq_alaeiThreshold_of_Q {p : ℝ} (hp : 1 < p) (hQ : AnonymousPricingConstant.Q p = 1) :
    p = alaeiThreshold :=
  eq_alaeiThreshold hp (by rw [alaeiQ_eq_Q hp, hQ])

/-- **`ρ` with the canonical functions.** For every real `p > 1` with
`AnonymousPricingConstant.Q p = 1`, `alaeiRho = 1 + AnonymousPricingConstant.R p`. By
`eq_alaeiThreshold_of_Q` such a `p` is `alaeiThreshold`.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, Theorem 1.1: `ρ = 1 + V(Q⁻¹(1))`. -/
theorem alaeiRho_eq {p : ℝ} (hp : 1 < p) (hQ : AnonymousPricingConstant.Q p = 1) :
    alaeiRho = 1 + AnonymousPricingConstant.R p := by
  rw [eq_alaeiThreshold_of_Q hp hQ]; rfl

/-- **Theorem 1.1, upper bound, with the canonical functions.** If a real `p > 1` satisfies
`AnonymousPricingConstant.Q p = 1`, then `IsTriangularAPBound (1 + AnonymousPricingConstant.R p)`:
for every `n`, all `v q : Fin n → ℝ` with `v i ≥ 0`, `q i ≥ 0` and `∑ q i ≤ 1`, and every real
`M` with `triPriceRev v q p' ≤ M` at every positive price `p'`,
`∑ v i * q i ≤ (1 + AnonymousPricingConstant.R p) * M`.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, Theorem 1.1 (upper bound), for program (P3). -/
theorem isTriangularAPBound_one_add_R {p : ℝ} (hp : 1 < p)
    (hQ : AnonymousPricingConstant.Q p = 1) :
    IsTriangularAPBound (1 + AnonymousPricingConstant.R p) :=
  alaeiRho_eq hp hQ ▸ isTriangularAPBound_alaeiRho

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
