/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Travelling waves of pressure-limited cell population growth

A cell density `ρ(t, x) ≥ 0` moves down gradients of the cell pressure `p = Π(ρ)`
with mobility `μ > 0` and grows at pressure-dependent net rate `G(p)`:
`∂ₜρ - μ div(ρ ∇p) = G(p) ρ`. With `G' < 0`, `G(P) = 0` for the homeostatic
pressure `P > 0`, and `Π(0) = 0`, `Π' > 0` on positive densities, there are in one
space dimension a speed `c > 0` and a nonnegative, nonincreasing profile `ρ(z)`,
`z = x - ct`, solving `-c ρ' - μ (ρ p')' = G(p) ρ` with `ρ → Π⁻¹(P)` as
`z → -∞` and `ρ → 0` as `z → +∞`: a front connecting the homeostatic density
behind it to empty space ahead of it.

Sources: M. A. J. Chaplain, T. Lorenzi and F. R. Macfarlane, "Bridging the gap
between individual-based and continuum models of growing cell populations",
arXiv:1812.05872 (2018), Section 4.1 (Theorem 1),
https://doi.org/10.48550/arXiv.1812.05872.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Order.Monotone.Basic

@[expose] public section

namespace WantedExt.Biology.PressureLimitedGrowthTravellingWaveWanted

open Filter Topology
open scoped ContDiff

/-- Standing hypotheses on the net growth rate `G` of cells at pressure `p`, for a real parameter
`P`: `G` is smooth, `G'(p) < 0` for every `p`, and `G(P) = 0`. In Chaplain, Lorenzi and Macfarlane
(2018), assumption (2), `P > 0` is the homeostatic pressure at which cell death balances
division. -/
structure IsPressureLimitedGrowth (G : ℝ → ℝ) (P : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ G
  deriv_neg : ∀ p, deriv G p < 0
  homeostatic : G P = 0

/-- Standing hypotheses on the barotropic pressure law `Π`, the pressure as a function of the
cell density `ρ`: `Π` is smooth, `Π(0) = 0` and `Π'(ρ) > 0` for every `ρ > 0` (for example
`Π(ρ) = K ρⁿ` with `K > 0` and a natural number `n ≥ 2`), as in assumption (3) of Chaplain,
Lorenzi and Macfarlane (2018). -/
structure IsBarotropicPressure (press : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ press
  at_zero : press 0 = 0
  deriv_pos : ∀ ρ, 0 < ρ → 0 < deriv press ρ

/-- The product `ρ(z) p'(z)` for a profile `ρ` and the pressure `p(z) = Π(ρ(z))`, where `p'` is
the derivative of `p` (taken to be `0` where `p` is not differentiable). The cell flux in
equation (1) of Chaplain, Lorenzi and Macfarlane (2018) is `-μ ρ p'`. -/
noncomputable def pressureFlux (press ρ : ℝ → ℝ) : ℝ → ℝ :=
  fun z => ρ z * deriv (fun y => press (ρ y)) z

/-- For a net growth rate `G`, a pressure law `Π`, a mobility `μ`, a real speed `c` and a density
`ρ_M`, `ρ` is the profile of a **travelling wave** of speed `c` connecting `ρ_M` to `0`: `ρ` is
twice continuously differentiable, nonnegative and nonincreasing, `ρ(z) → ρ_M` as `z → -∞` and
`ρ(z) → 0` as `z → +∞`, and `-c ρ'(z) - μ (ρ p')'(z) = G(p(z)) ρ(z)` for every `z`, with
`p(z) = Π(ρ(z))`; derivatives are taken to be `0` where they do not exist. -/
def IsTravellingWave (G press : ℝ → ℝ) (μ c ρM : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 ρ ∧ (∀ z, 0 ≤ ρ z) ∧ Antitone ρ ∧
    Tendsto ρ atBot (𝓝 ρM) ∧ Tendsto ρ atTop (𝓝 0) ∧
    ∀ z, -c * deriv ρ z - μ * deriv (pressureFlux press ρ) z
      = G (press (ρ z)) * ρ z

/-- **Existence of a monotone travelling front for pressure-limited growth** (Chaplain, Lorenzi
and Macfarlane 2018, Section 4.1, Theorem 1). Let the net growth rate `G` be smooth with
`G'(p) < 0` for every `p` and `G(P) = 0` for the homeostatic pressure `P > 0`, let the pressure
law `Π` be smooth with `Π(0) = 0` and `Π'(ρ) > 0` for every `ρ > 0`, let the mobility be
`μ > 0`, and let `ρ_M > 0` satisfy `Π(ρ_M) = P`. Then there are a wave speed `c > 0` and a twice
continuously differentiable profile `ρ` that is nonnegative and nonincreasing, tends to `ρ_M` as
`z → -∞` and to `0` as `z → +∞`, and solves `-c ρ' - μ (ρ p')' = G(p) ρ` with `p(z) = Π(ρ(z))`:
the invading population is a front connecting the homeostatic density behind it to empty space
ahead of it.

The twice continuous differentiability of `ρ` is the classical-solution reading of "solution of
(24)"; the source takes `G` and `Π` smooth together with (2) and (3), and writes the left limit
as `Π⁻¹(P)`, rendered here as the hypotheses `ρ_M > 0` and `Π(ρ_M) = P`, which make `Π⁻¹(P)`
well defined.

Source: M. A. J. Chaplain, T. Lorenzi and F. R. Macfarlane, "Bridging the gap between
individual-based and continuum models of growing cell populations", arXiv:1812.05872 (2018),
Section 2 (individual-based model), Section 3 (formal derivation of the continuum model),
Section 4.1 (Theorem 1), https://doi.org/10.48550/arXiv.1812.05872. -/
public theorem_wanted exists_travellingWave {G press : ℝ → ℝ} {μ P ρM : ℝ}
    (hμ : 0 < μ) (hP : 0 < P) (hG : IsPressureLimitedGrowth G P)
    (hpress : IsBarotropicPressure press)
    (hρM : 0 < ρM) (hPρM : press ρM = P) :
    ∃ c ρ, 0 < c ∧ IsTravellingWave G press μ c ρM ρ

end WantedExt.Biology.PressureLimitedGrowthTravellingWaveWanted
