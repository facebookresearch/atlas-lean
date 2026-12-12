/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.AgingRateComparison
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Eigenprofiles and sensitivity of the Malthus parameter

The eigenproblem uses Lebesgue densities on the active age-speed rectangle.
The characteristic equation instead uses probability measures and also admits
point masses. Normalization of each eigenprofile is part of the eigenproblem.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eqs. (3)–(4), Theorem 5 and Lemma 7.
-/

@[expose] public section

open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace Domains.Biology.Demography.AgingRateVariability

/-- The incoming-flux eigenprofile with total incoming flux `c`. In particular,
the factor `1/v` converts the flux into the age density at birth.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (3), Lemma 7. -/
noncomputable def directProfile (h : Hazard) (r : SpeedDensity) (growth c a v : ℝ) : ℝ :=
  c * r.density v / v * survival h.rate a * discountAt growth a v

/-- The reproductive value at age `a`, up to scale `c`, expressed as a discounted
remaining-division integral conditional on survival to `a`. The representation
cancels the direct profile's common speed-density factor before evaluation and
so is meaningful also at a speed where `ρ(v)=0`.

Derived here by cancelling the common factors in the adjoint formula, on the
active age domain and at positive speed.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (4), Lemma 7. -/
noncomputable def adjointProfile (h : Hazard) (growth c a v : ℝ) : ℝ :=
  c * (∫ s in Ioi a, discountAt growth s v ∂(divisionLaw h)) /
    (survival h.rate a * discountAt growth a v)

/-- The normalized direct and adjoint eigenproblem, with the stated age and
speed regularity on the phase domain. It does not require either spatial
profile to obey an artificial boundary value at a finite terminal age.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eqs. (3)–(4), Theorem 3 and Lemma 7. -/
structure IsEigenpair (h : Hazard) (r : SpeedDensity) (growth : ℝ)
    (N φ : ℝ → ℝ → ℝ) : Prop where
  growth_pos : 0 < growth
  direct : IsPopulationSolution h r (fun t a v => Real.exp (growth * t) * N a v)
  speed_continuous : ∀ a ∈ ageDomain h.last,
    ContinuousOn (N a) r.domain ∧ ContinuousOn (φ a) r.domain
  age_regular : ∀ v ∈ r.domain,
    ContDiffOn ℝ 1 (fun a => N a v) (ageDomain h.last) ∧
    ContDiffOn ℝ 1 (fun a => φ a v) (ageDomain h.last)
  age_bounded : ∀ v ∈ r.domain,
    Bornology.IsBounded ((fun a => N a v) '' ageDomain h.last) ∧
    Bornology.IsBounded ((fun a => φ a v) '' ageDomain h.last)
  adjoint : ∀ a ∈ ageDomain h.last, ∀ v ∈ r.domain,
    0 ≤ φ a v ∧ IntegrableOn (fun w => φ 0 w * r.density w) r.domain ∧ ∃ d,
      HasDerivWithinAt (fun s => φ s v) d (ageDomain h.last) a ∧
      v * d + v * h.rate a * (2 * (∫ w in r.domain, φ 0 w * r.density w) - φ a v) =
        growth * φ a v
  direct_normalized :
    IntegrableOn (fun z : ℝ × ℝ => N z.1 z.2) (ageDomain h.last ×ˢ r.domain) (volume.prod volume) ∧
    (∫ z in ageDomain h.last ×ˢ r.domain, N z.1 z.2 ∂(volume.prod volume)) = 1
  pair_normalized : IntegrableOn (fun z : ℝ × ℝ => N z.1 z.2 * φ z.1 z.2)
      (ageDomain h.last ×ˢ r.domain) (volume.prod volume) ∧
    (∫ z in ageDomain h.last ×ˢ r.domain, N z.1 z.2 * φ z.1 z.2 ∂(volume.prod volume)) = 1

/-- The reference time-weighted Laplace integral, equal to minus the growth
partial derivative of the single-daughter characteristic at constant speed.
It is positive at the positive reference root for the source's division law.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Theorem 5 and Proposition 9. -/
noncomputable def referenceMoment (h : Hazard) (growth m : ℝ) : ℝ :=
  ∫ a, (a / m) * discountAt growth a m ∂(divisionLaw h)

/-- The corrected second derivative of the implicit growth root at zero spread.
The speed variance multiplies a curvature with the additional factor `1/m²`.
The quotient is used only where the reference moment is strictly positive.

Derived here by implicit differentiation of Eq. (11). The printed Theorem 5
and Proposition 9 omit the speed-square factor.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (11), Theorem 5, Proposition 9. -/
noncomputable def spreadCurvature (h : Hazard) (ν : Measure ℝ) (growth : ℝ) : ℝ :=
  let m := meanSpeed ν
  speedVariance ν / m ^ 2 / referenceMoment h growth m *
    ∫ a, (growth * a / m) * (growth * a / m - 2) * discountAt growth a m ∂(divisionLaw h)

end Domains.Biology.Demography.AgingRateVariability
