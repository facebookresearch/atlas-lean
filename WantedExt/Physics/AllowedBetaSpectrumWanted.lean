/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The allowed beta spectrum shape -/

open MeasureTheory Filter Topology Set

namespace WantedExt.Physics

open Real

/-- Work in units with `m_e * c ^ 2 = 1` for energies and `m_e * c = 1` for momenta, and let
`W₀ > 1`. For `W ≥ 1` let `p W = √(W ^ 2 - 1)`, and define the allowed beta spectrum shape
`ρ W = p W * W * (W₀ - W) ^ 2` for `1 ≤ W ≤ W₀` and `ρ W = 0` otherwise; with kinetic energy
`T = W - 1` and endpoint `Q = W₀ - 1` this is the allowed spectrum
`N T ∝ p * E * (Q - T) ^ 2` with a
constant shape factor and the Coulomb correction factor set to `1`. Then:

1. `ρ` is continuous and nonnegative, and positive exactly on `(1, W₀)`; hence `ρ` is integrable
   with `Z = ∫ W, ρ W` satisfying `0 < Z`, and `ρ / Z` is a probability density: it is nonnegative
   with integral `1`;
2. `ρ W / (W₀ - W) ^ 2 → p W₀ * W₀` as `W → W₀⁻`;
3. `ρ W / √(W - 1) → √2 * (W₀ - 1) ^ 2` as `W → 1⁺`;
4. on `(1, W₀)` the Kurie function `√(ρ W / (p W * W))` equals `W₀ - W`.

The density is a mathematical model only: the Coulomb factor, forbidden shapes and every measured
value lie outside it.

Sources: "Beta decay", Wikipedia (revision 1387075637), sections "Beta emission spectrum" and
"Kurie plot". The originals, E. Fermi, *Versuch einer Theorie der β-Strahlen. I*, Zeitschrift für
Physik 88 (1934), 161–177, and F. N. D. Kurie, J. R. Richardson and H. C. Paxton, Physical Review 49
(1936), 368–381, are cited for attribution only and were not consulted. -/
public theorem_wanted allowedBetaSpectrum_shape {W₀ : ℝ} (hW₀ : 1 < W₀) :
    let ρ : ℝ → ℝ := fun W => if 1 ≤ W ∧ W ≤ W₀ then √(W ^ 2 - 1) * W * (W₀ - W) ^ 2 else 0
    (Continuous ρ ∧ (∀ W, 0 ≤ ρ W) ∧ (∀ W, 0 < ρ W ↔ W ∈ Ioo 1 W₀) ∧ Integrable ρ ∧
      0 < ∫ W, ρ W ∧ (∀ W, 0 ≤ ρ W / ∫ W', ρ W') ∧ ∫ W, ρ W / (∫ W', ρ W') = 1) ∧
    Tendsto (fun W => ρ W / (W₀ - W) ^ 2) (𝓝[<] W₀) (𝓝 (√(W₀ ^ 2 - 1) * W₀)) ∧
    Tendsto (fun W => ρ W / √(W - 1)) (𝓝[>] 1) (𝓝 (√2 * (W₀ - 1) ^ 2)) ∧
    ∀ W ∈ Ioo 1 W₀, √(ρ W / (√(W ^ 2 - 1) * W)) = W₀ - W

end WantedExt.Physics
