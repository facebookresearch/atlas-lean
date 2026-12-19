/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Half-slope of the Marcus rate at small driving force

For the Marcus rate `k(ΔG°) = A exp(-(ΔG° + λ)² / (4 λ k_B T))`, the logarithmic rate ratio
`ln(k / k(0))` is an exact quadratic in the dimensionless driving force `u = -ΔG° / k_B T`, with
slope one half at `u = 0`.

## References

* R. A. Marcus, *Electron transfer reactions in chemistry: theory and experiment*, Nobel
  Lecture (1992), p. 85, consequence of Eq. (5).
* A. Tokmakoff, *Time-Dependent Quantum Mechanics and Spectroscopy*, Chemistry LibreTexts
  edition, §19.4, Eq. 19.4.6.
-/

@[expose] public section

namespace WantedExt.Chemistry.MarcusHalfSlopeWanted

/-- **Half-slope of the Marcus rate at small driving force.** Let `A > 0`, `λ > 0` (the argument
`lam`) and `k_B T > 0` (the argument `kT`), and let `k(ΔG°) = A exp(-(ΔG° + λ)² / (4 λ k_B T))`
be the Marcus rate. Then

* `k(0) = A exp(-λ / (4 k_B T))`;
* `ln k(ΔG°) = ln k(0) - ΔG° / (2 k_B T) - (ΔG°)² / (4 λ k_B T)` for every real `ΔG°`, exactly;
* with the dimensionless driving force `u = -ΔG° / k_B T`, that is `ΔG° = -k_B T u`,
  `ln(k / k(0)) = u / 2 - (k_B T / (4 λ)) u²` for every real `u`;
* so the logarithmic rate ratio, as a function of `u`, has derivative `1 / 2` at `u = 0`.

The page's remark that the quadratic term is small compared with the linear one for
`|ΔG°| ≪ λ` is informal and not part of this statement.

Sources: Marcus, Nobel Lecture (1992), p. 85 (slope one half for small free energies of
reaction); Tokmakoff, §19.4, Eq. 19.4.6. -/
public theorem_wanted marcus_half_slope {A lam kT : ℝ} (hA : 0 < A) (hlam : 0 < lam)
    (hkT : 0 < kT) :
    let k : ℝ → ℝ := fun ΔG => A * Real.exp (-(ΔG + lam) ^ 2 / (4 * lam * kT))
    k 0 = A * Real.exp (-lam / (4 * kT)) ∧
    (∀ ΔG : ℝ, Real.log (k ΔG) = Real.log (k 0) - ΔG / (2 * kT) - ΔG ^ 2 / (4 * lam * kT)) ∧
    (∀ u : ℝ, Real.log (k (-(kT * u)) / k 0) = u / 2 - kT / (4 * lam) * u ^ 2) ∧
    HasDerivAt (fun u : ℝ => Real.log (k (-(kT * u)) / k 0)) (1 / 2) 0

end WantedExt.Chemistry.MarcusHalfSlopeWanted
