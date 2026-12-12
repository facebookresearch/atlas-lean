/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Exponential
public import PhyslibExt.Chemistry.Thermodynamics.Entropy

namespace WantedExt.Physics

/-- In the two-rate ratchet and pawl model, let `ν, ε, θ, T₁, T₂, kB > 0` be real,
with symbolic Boltzmann constant `kB`, and let the real load torque satisfy `L ≥ 0`.
At load `ℓ`, the forward rate is `ν * exp (-(ε + ℓ * θ) / (kB * T₁))`, the backward
rate is `ν * exp (-ε / (kB * T₂))`, and the net forward rate is their difference
`R ℓ = ν * (exp (-(ε + ℓ * θ) / (kB * T₁)) - exp (-ε / (kB * T₂)))`.
The bookkeeping triple is (heat drawn from bath 1, work on the load, heat given to bath 2):
a forward step has `(ε + ℓ * θ, ℓ * θ, ε)` and a backward step has its negative.

At equal temperatures, `R L = 0` for zero load and `R L < 0` for positive load.
In general, `R L > 0` iff `L * θ < ε * (T₁ / T₂ - 1)`.
For `T₂ < T₁`, the stall torque `Lstar = ε * (T₁ - T₂) / (T₂ * θ)` satisfies
`Lstar * θ = ε * (T₁ - T₂) / T₂` and `R Lstar = 0`. Its per-step work/heat ratio
`Lstar * θ / (ε + Lstar * θ)` equals `1 - T₂ / T₁`, that is,
`Chemistry.Thermodynamics.carnotEfficiency T₂ T₁`. This is the model's per-step ratio;
heat conduction through the mechanical coupling is outside the model.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), Sections 46-1 to 46-4,
https://www.feynmanlectures.caltech.edu/I_46.html; J. M. R. Parrondo and P. Español,
“Criticism of Feynman's analysis of the ratchet as an engine”, *American Journal of Physics*
64 (1996), 1125–1130, https://doi.org/10.1119/1.18393. -/
public theorem_wanted twoTemperatureRatchetPawl_balance_stall
    (ν ε θ T₁ T₂ kB L : ℝ) (hν : 0 < ν) (hε : 0 < ε) (hθ : 0 < θ)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hkB : 0 < kB) (hL : 0 ≤ L) :
    let forwardRate : ℝ → ℝ := fun ℓ => ν * Real.exp (-(ε + ℓ * θ) / (kB * T₁))
    let backwardRate : ℝ := ν * Real.exp (-ε / (kB * T₂))
    let R : ℝ → ℝ := fun ℓ =>
      ν * (Real.exp (-(ε + ℓ * θ) / (kB * T₁)) - Real.exp (-ε / (kB * T₂)))
    let step : Bool → ℝ → ℝ × ℝ × ℝ := fun forward ℓ =>
      if forward then (ε + ℓ * θ, ℓ * θ, ε) else (-(ε + ℓ * θ), -(ℓ * θ), -ε)
    let Lstar : ℝ := ε * (T₁ - T₂) / (T₂ * θ)
    R L = forwardRate L - backwardRate ∧
    step true L = (ε + L * θ, L * θ, ε) ∧
    step false L = (-(ε + L * θ), -(L * θ), -ε) ∧
    (T₁ = T₂ → L = 0 → R L = 0) ∧
    (T₁ = T₂ → 0 < L → R L < 0) ∧
    (0 < R L ↔ L * θ < ε * (T₁ / T₂ - 1)) ∧
    (T₂ < T₁ →
      Lstar * θ = ε * (T₁ - T₂) / T₂ ∧ R Lstar = 0 ∧
      Lstar * θ / (ε + Lstar * θ) = 1 - T₂ / T₁ ∧
      Lstar * θ / (ε + Lstar * θ) = Chemistry.Thermodynamics.carnotEfficiency T₂ T₁)

end WantedExt.Physics
