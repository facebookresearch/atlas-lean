/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.Prod

/-! # Maldacena's single-field consistency relation -/

open Set Filter Real
open scoped Topology

@[expose] public section

noncomputable section

namespace WantedExt.Physics.Cosmology

/-- Tree-level scalar power spectrum of canonical single-field slow-roll inflation (units
`c = ħ = M_Pl = 1`): `P_ζ(k) = H² / (4 ε k³)`. -/
def cosmoSlowRollPower (H ε k : ℝ) : ℝ :=
  H ^ 2 / (4 * ε * k ^ 3)

/-- Maldacena's tree-level single-field slow-roll curvature bispectrum (JHEP 05 (2003) 013,
Eq. (4.5), units `c = ħ = M_Pl = 1`) in terms of the potential slow-roll parameters `ε, η`:
`B_ζ(k₁, k₂, k₃) = (H⁴ / (32 ε² k₁³ k₂³ k₃³)) * ((3ε - 2η) ∑ kᵢ³ + ε ∑_{i ≠ j} kᵢ kⱼ²
  + 8ε (∑_{i < j} kᵢ² kⱼ²) / (k₁ + k₂ + k₃))`. -/
def cosmoMaldacenaBispectrum (H ε η k₁ k₂ k₃ : ℝ) : ℝ :=
  let sum3 := k₁ ^ 3 + k₂ ^ 3 + k₃ ^ 3
  let cross := k₁ * k₂ ^ 2 + k₂ * k₁ ^ 2 + k₁ * k₃ ^ 2 + k₃ * k₁ ^ 2 +
    k₂ * k₃ ^ 2 + k₃ * k₂ ^ 2
  let sym2 := k₁ ^ 2 * k₂ ^ 2 + k₂ ^ 2 * k₃ ^ 2 + k₃ ^ 2 * k₁ ^ 2
  H ^ 4 / (32 * ε ^ 2 * k₁ ^ 3 * k₂ ^ 3 * k₃ ^ 3) *
    ((3 * ε - 2 * η) * sum3 + ε * cross + 8 * ε * sym2 / (k₁ + k₂ + k₃))

end WantedExt.Physics.Cosmology

end

end

namespace WantedExt.Physics.Cosmology

/-- **Maldacena's single-field slow-roll bispectrum and squeezed consistency relation.** Units
`c = ħ = M_Pl = 1`. In canonical single-field slow-roll inflation with Hubble parameter `H > 0`
and slow-roll parameters `ε > 0`, `η ∈ ℝ`, the spectral tilt is `n_s - 1 = 2η - 6ε`, the
tree-level power spectrum is `P_ζ(k) = H² / (4 ε k³)` (`cosmoSlowRollPower`), and the tree-level
curvature bispectrum derived from the cubic Einstein–scalar action is `cosmoMaldacenaBispectrum`.
Then:

1. **Squeezed-limit consistency relation:** for every fixed short mode `k₃ > 0`, as `k₁ → 0⁺`
   and `k₂ → k₃` (corresponding to `k₁ → 0`, `k₂ → -k₃` for a closed triangle),
   `B_ζ(k₁, k₂, k₃) / (P_ζ(k₁) P_ζ(k₃)) → 6ε - 2η = -(n_s - 1)`.
2. **Equilateral amplitude:** for every `k > 0`,
   `B_ζ(k, k, k) / P_ζ(k)² = (23ε - 6η) / 2 = (3/2)(-(n_s - 1)) + (5/2) ε`.
3. **Rescaling tilt identity:** for any `C¹` power spectrum `P > 0` on `(0, ∞)` with spectral
   index `n_s(k) - 1 = d ln(k³ P(k)) / d ln k`, the dilation response of `e^{-3λ} P(e^{-λ} k)`
   at `λ = 0` equals `-(n_s(k) - 1) P(k)`.

The in-in derivation of `cosmoMaldacenaBispectrum` from the cubic gravitational action is not
formalized here; the theorem verifies its squeezed and equilateral limits and the Creminelli–
Zaldarriaga dilation-response identity.

Sources: J. Maldacena, "Non-Gaussian features of primordial fluctuations in single field
inflationary models", JHEP 05 (2003), 013, Eqs. (4.5)–(4.9),
https://doi.org/10.1088/1126-6708/2003/05/013; P. Creminelli and M. Zaldarriaga, "Single field
consistency relation for the 3-point function", JCAP 10 (2004), 006,
https://doi.org/10.1088/1475-7516/2004/10/006. -/
public theorem_wanted maldacena_consistency_relation (H ε η k₃ : ℝ) (hH : 0 < H) (hε : 0 < ε)
    (hk₃ : 0 < k₃) :
    let nsMinusOne : ℝ := 2 * η - 6 * ε
    Tendsto
      (fun p : ℝ × ℝ => cosmoMaldacenaBispectrum H ε η p.1 p.2 k₃ /
        (cosmoSlowRollPower H ε p.1 * cosmoSlowRollPower H ε k₃))
      (𝓝[>] 0 ×ˢ 𝓝 k₃) (𝓝 (-nsMinusOne)) ∧
    cosmoMaldacenaBispectrum H ε η k₃ k₃ k₃ / cosmoSlowRollPower H ε k₃ ^ 2 =
      (23 * ε - 6 * η) / 2 ∧
    ∀ (P : ℝ → ℝ), (∀ k, 0 < k → 0 < P k) → ContDiffOn ℝ 1 P (Ioi 0) →
      let ns := fun k : ℝ => 1 + k * deriv (fun s => s ^ 3 * P s) k / (k ^ 3 * P k)
      deriv (fun l : ℝ => Real.exp (-3 * l) * P (Real.exp (-l) * k₃)) 0 =
        -(ns k₃ - 1) * P k₃

end WantedExt.Physics.Cosmology
