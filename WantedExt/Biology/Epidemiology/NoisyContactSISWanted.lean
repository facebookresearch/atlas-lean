/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NoisyContactSISOU
public import MathlibExt.Probability.Diffusion.SpeedMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Analytic stationary-law statements for the noisy-contact SIS model

These statements concern the classical one-dimensional forward equation and the specified
approximate OU closure. They do not identify the latter with the colored-noise process's
exact invariant law. The boundary atom and the interior probability densities are different
objects; no assertion of pathwise convergence is made here.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, §§2–3 and Appendices A–B.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Domains.Biology.Epidemiology.NoisyContactSIS

/-- Normalize a shape by its integral on `(0,1)`. It represents a probability density
there when the shape is nonnegative with finite positive integral.

Derived here using the real integral and its totalized division convention.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, (15), (17), and (A14). -/
noncomputable def normalizedOnUnit (shape : ℝ → ℝ) (x : ℝ) : ℝ :=
  shape x / ∫ y in Ioo (0 : ℝ) 1, shape y

/-- The measure with the normalized shape as density on `(0,1)`, and no endpoint atoms.

Derived here using Lebesgue measure restricted to the open interval.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, (15) and (17). -/
noncomputable def lawFromShape (shape : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (normalizedOnUnit shape x))

/-- Weak stationarity for a probability law on `[0,1]`: each smooth test-function
generator is integrable and has zero integral. `a` is the variance coefficient,
so the second-order coefficient is `a/2`.

Derived here by the weak no-flux formulation of the stationary forward equation.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, (A2) and (A4). -/
def IsWeakStationaryLaw (b a : ℝ → ℝ) (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ν ((Icc (0 : ℝ) 1)ᶜ) = 0 ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ →
      Integrable (fun x => b x * deriv φ x + a x / 2 * deriv (deriv φ) x) ν ∧
      (∫ x, (b x * deriv φ x + a x / 2 * deriv (deriv φ) x) ∂ν) = 0

/-- The stationary white-noise density shape is proportional to the speed density
computed from the forward equation's corrected drift and variance coefficient, at
any interior basepoint.

Derived here by expressing the stationary formula (A3) using the speed density.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, (15) and (A2)–(A3). -/
theorem_wanted whiteShape_eq_mul_speedDensity (kind : Interpretation) {lam gamma sigma c : ℝ}
    (hg : 0 < gamma) (hl : gamma < lam) (hs : 0 < sigma) (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ k > 0, ∀ x ∈ Ioo (0 : ℝ) 1,
      whiteShape kind (lam / gamma) (sigma ^ 2 / lam) x =
      k * MathlibExt.Probability.Diffusion.speedDensityFrom (whiteDrift kind lam gamma sigma)
        (fun y => amplitude sigma y ^ 2) c x

/-- At `R₀ > 1` and positive relative variance, the white interior shape is integrable
exactly below the strict Itô threshold, or always under the Stratonovich convention.
The threshold equality is nonintegrable (an `x⁻¹` divergence).

Derived here: the equality case is read directly from the endpoint power in (15).

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, (15)–(16) and Appendix B. -/
theorem_wanted whiteShape_integrable_iff (kind : Interpretation) {R q : ℝ}
    (hR : 1 < R) (hq : 0 < q) :
    IntegrableOn (whiteShape kind R q) (Ioo (0 : ℝ) 1) ↔
      kind = .stratonovich ∨ q < 2 * (1 - R⁻¹)

/-- In the normalizable parameter regimes the probability measure obtained from (15)
is an interior stationary law of the white-noise forward equation.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, (15)–(16) and (A2)–(A3). -/
theorem_wanted white_density_stationary (kind : Interpretation) {lam gamma sigma : ℝ}
    (hg : 0 < gamma) (hl : gamma < lam) (hs : 0 < sigma)
    (hregime : kind = .stratonovich ∨ sigma ^ 2 < 2 * (lam - gamma)) :
    IsWeakStationaryLaw (whiteDrift kind lam gamma sigma) (fun x => amplitude sigma x ^ 2)
      (lawFromShape (whiteShape kind (lam / gamma) (sigma ^ 2 / lam)))

/-- At or above the Itô noise threshold, the stationary probability law of the forward
problem on `[0,1]` is the boundary Dirac law at zero, rather than a normalized (15).

Derived here: the threshold equality is included by the nonintegrable exponent `-1`.
The statement is about stationary laws, not almost-sure convergence at equality.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, §3.1 region IV, (16),
and Appendix B.1. -/
theorem_wanted ito_stationaryLaw_iff_dirac_zero {lam gamma sigma : ℝ}
    (hg : 0 < gamma) (hl : gamma < lam) (hs : 0 < sigma)
    (hregime : 2 * (lam - gamma) ≤ sigma ^ 2) (ν : Measure ℝ) :
    IsWeakStationaryLaw (whiteDrift .ito lam gamma sigma) (fun x => amplitude sigma x ^ 2) ν ↔
      ν = Measure.dirac 0

/-- The interior white-noise shape diverges at the left endpoint precisely when its
power of `x` is negative. This describes the boundary peak of the density, not a point mass.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, Appendix B.1–B.2. -/
theorem_wanted white_boundary_diverges_iff (kind : Interpretation) {R q : ℝ}
    (hR : 1 < R) (hq : 0 < q) :
    Tendsto (whiteShape kind R q) (𝓝[>] 0) atTop ↔
      2 * (1 - R⁻¹) / q - 2 + kind.weight < 0

/-- The larger candidate root of the white mode quadratic. To represent an interior
mode, the discriminant must be positive and this root must belong to `(0,1)`.

Derived here by rescaling both root formulas with `w=(2-ϖ)q/2`.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, (B22) and (B26). -/
noncomputable def whitePlusRoot (kind : Interpretation) (R q : ℝ) : ℝ :=
  let w := (2 - kind.weight) * q / 2
  (3 * w - 1 + Real.sqrt ((1 + w) ^ 2 - 8 * w / R)) / (4 * w)

/-- If the larger root is simple and lies in the open interval, it is a strict local
maximum of the white density shape. Its derivative along the relative-variance parameter
has the sign of its displacement from `1/2`.

Derived here: the sign description distinguishes the branches without extrapolating the
low-noise branch beyond a range where it exists. At large variance the Stratonovich
shape can regain an interior maximum even for `1 < R < 1.5`.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, (B20)–(B27). -/
theorem_wanted whitePlusRoot_mode_and_drift (kind : Interpretation) {R q : ℝ}
    (hR : 1 < R) (hq : 0 < q)
    (hdisc : let w := (2 - kind.weight) * q / 2; 0 < (1 + w) ^ 2 - 8 * w / R)
    (hx : whitePlusRoot kind R q ∈ Ioo (0 : ℝ) 1) :
    let x := whitePlusRoot kind R q
    (∃ ε > 0, ∀ y ∈ Ioo (0 : ℝ) 1, 0 < |y - x| → |y - x| < ε →
      whiteShape kind R q y < whiteShape kind R q x) ∧
    ∃ d, HasDerivAt (whitePlusRoot kind R) d q ∧
      (0 < d ↔ 1 / 2 < x) ∧ (d < 0 ↔ x < 1 / 2)

/-- The closed-form OU law is weakly stationary for the approximate forward equation
with the explicit coefficient (A16) and `a=tau*(lam-gamma)`. Formula (A8) gives the
zero-current interior solution; weak stationarity also requires endpoint control.

Derived here: dividing by the drift `h` in (A13) and (A15) introduces a pole at
`x* = 1 - gamma / lam`, where the diffusion and exponential weight are regular and
positive. The displayed reciprocal-square integrals diverge there. Splitting at
`x*` and dropping the internal boundary terms does not justify (A11). This does not
refute stationarity for the fixed equation. Neither moment self-consistency nor
stationarity of the exact coupled colored-noise process is asserted.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, (17)–(19), (A4),
(A8), (A13), (A15), and (A16). -/
theorem_wanted ou_density_stationary_approximation {lam gamma sigma tau : ℝ}
    (hg : 0 < gamma) (hl : gamma < lam) (hs : 0 < sigma) (ht : 0 < tau) :
    let R := lam / gamma
    let a := tau * (lam - gamma)
    IsWeakStationaryLaw
      (fun x => drift lam gamma x + sigma * (1 - 2 * x) * amplitude sigma x * ouClosure R a x)
      (fun x => 2 * amplitude sigma x ^ 2 * ouClosure R a x)
      (lawFromShape (ouShape R (sigma ^ 2 / lam) a))

/-- For `R₀ > 1` and positive relative variance, the normalized approximate OU density
converges at each interior point to the normalized Stratonovich density as the relative
correlation time tends to zero from above.

Derived here: normalization removes shape factors independent of `x`; a limit of the
unscaled right side of (17) is not asserted.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, end of §3.2 and (A4)–(A5). -/
theorem_wanted ou_density_tendsto_stratonovich {R q x : ℝ}
    (hR : 1 < R) (hq : 0 < q) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun a => normalizedOnUnit (ouShape R q a) x) (𝓝[>] 0)
      (𝓝 (normalizedOnUnit (whiteShape .stratonovich R q) x))

/-- In either white-noise interpretation, when `R₀ > 1.5` there is a relative noise
variance with an integrable shape, an unbounded peak at zero, and a strict interior
local maximum. This is the bimodal stage; it is not a claim that smaller `R₀` values
can never be bimodal at larger Stratonovich noise.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, §3.1 Types 2–3 and Appendix B. -/
theorem_wanted white_has_bimodal_stage (kind : Interpretation) {R : ℝ} (hR : 3 / 2 < R) :
    ∃ q > 0, IntegrableOn (whiteShape kind R q) (Ioo (0 : ℝ) 1) ∧
      Tendsto (whiteShape kind R q) (𝓝[>] 0) atTop ∧
      ∃ x ∈ Ioo (0 : ℝ) 1, ∃ ε > 0, ∀ y ∈ Ioo (0 : ℝ) 1,
        0 < |y - x| → |y - x| < ε → whiteShape kind R q y < whiteShape kind R q x

/-- As positive correlation times tend to zero, the OU covariance converges to
white-noise covariance in the sense of its integral against continuous compactly
supported tests. The limiting Dirac mass is scaled by `sigma²`.

Derived here by specifying the test-function meaning of the covariance limit.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, paragraph following (9). -/
theorem_wanted ou_covariance_tendsto_whiteNoise (sigma : ℝ) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (hcompact : HasCompactSupport φ) :
    Tendsto (fun tau : ℝ => ∫ u : ℝ, sigma ^ 2 / (2 * tau) * Real.exp (-|u| / tau) * φ u)
      (𝓝[>] 0) (𝓝 (sigma ^ 2 * φ 0))

end Domains.Biology.Epidemiology.NoisyContactSIS
