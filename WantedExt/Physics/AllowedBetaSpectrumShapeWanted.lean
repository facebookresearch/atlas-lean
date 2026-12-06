/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Allowed beta spectrum shape and endpoint behavior -/

open MeasureTheory Filter Topology Set

namespace WantedExt.Physics

/-- In energy units `m_e * c ^ 2 = 1` and momentum units `m_e * c = 1`, let `W₀ > 1`,
`p W = √(W ^ 2 - 1)`, and let `ρ W = p W * W * (W₀ - W) ^ 2` on `[1, W₀]`, zero elsewhere.
With kinetic energy `T = W - 1` and endpoint `Q = W₀ - 1`, this is the allowed spectrum
`N T ∝ p * E * (Q - T) ^ 2` with constant shape factor and Coulomb correction `1`.

The density is continuous, nonnegative, positive exactly on `(1, W₀)`, and integrable.
Its normalizing integral `Z` is a positive finite real number, and `ρ / Z` is an integrable,
nonnegative probability density with integral `1`. At `W₀` the density vanishes quadratically,
with positive leading coefficient `p W₀ * W₀` and derivative `0`. At `1` it vanishes like
`√(W - 1)`, with positive leading coefficient `√2 * (W₀ - 1) ^ 2` and infinite right-hand
slope. The endpoint ratio limits use punctured one-sided neighborhoods. On `(1, W₀)` the Kurie
function `√(ρ W / (p W * W))` equals the affine continuation `L W = W₀ - W`, whose unique
zero on the real line is `W₀`.

Source: ["Beta decay", Wikipedia, revision 1387075637][beta], sections "Beta emission spectrum"
and "Kurie plot". The model fixes the Coulomb correction to `1`; forbidden transitions,
measured values and neutrino-mass corrections are outside its scope.

[beta]: https://en.wikipedia.org/w/index.php?title=Beta_decay&oldid=1387075637 -/
public theorem_wanted allowedBetaSpectrum_shape_endpoints {W₀ : ℝ} (hW₀ : 1 < W₀) :
    let p : ℝ → ℝ := fun W => Real.sqrt (W ^ 2 - 1)
    let ρ : ℝ → ℝ := fun W => if 1 ≤ W ∧ W ≤ W₀ then p W * W * (W₀ - W) ^ 2 else 0
    let Z : ℝ := ∫ W, ρ W
    let f : ℝ → ℝ := fun W => ρ W / Z
    let K : ℝ → ℝ := fun W => Real.sqrt (ρ W / (p W * W))
    let L : ℝ → ℝ := fun W => W₀ - W
    (Continuous ρ ∧ (∀ W : ℝ, 0 ≤ ρ W) ∧
      (∀ W : ℝ, 0 < ρ W ↔ W ∈ Ioo 1 W₀) ∧ Integrable ρ ∧ 0 < Z) ∧
    (Integrable f ∧ (∀ W : ℝ, 0 ≤ f W) ∧ (∫ W, f W) = 1) ∧
    (ρ W₀ = 0 ∧
      Tendsto (fun W => ρ W / (W₀ - W) ^ 2) (𝓝[<] W₀) (𝓝 (p W₀ * W₀)) ∧
      0 < p W₀ * W₀ ∧ HasDerivAt ρ 0 W₀) ∧
    (ρ 1 = 0 ∧
      Tendsto (fun W => ρ W / Real.sqrt (W - 1)) (𝓝[>] (1 : ℝ))
        (𝓝 (Real.sqrt 2 * (W₀ - 1) ^ 2)) ∧
      0 < Real.sqrt 2 * (W₀ - 1) ^ 2 ∧
      Tendsto (fun W => (ρ W - ρ 1) / (W - 1)) (𝓝[>] (1 : ℝ)) atTop) ∧
    (∀ W ∈ Ioo 1 W₀, K W = L W) ∧
    (∀ W V t : ℝ, L ((1 - t) * W + t * V) = (1 - t) * L W + t * L V) ∧
    (∀ W : ℝ, L W = 0 ↔ W = W₀)

end WantedExt.Physics
