/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Marcus cross relation

If every rate constant is a common prefactor times the Boltzmann factor of its Marcus barrier,
and the cross-reaction reorganization energy is the mean of the self-exchange ones, the
cross-reaction rate is determined by the two self-exchange rates and the equilibrium constant.

## References

* I. Bertini, H. B. Gray, S. J. Lippard and J. S. Valentine, *Bioinorganic Chemistry*,
  Chemistry LibreTexts edition, §6.8, Eqs. 6.17, 6.22–6.24 and 6.26a–b.
* R. A. Marcus, *Electron transfer reactions in chemistry: theory and experiment*, Nobel
  Lecture (1992), p. 82, Eq. (10).
-/

@[expose] public section

namespace WantedExt.Chemistry.MarcusCrossRelationWanted

open Filter Asymptotics
open scoped Topology

/-- **The Marcus cross relation.** Use molar energies, with `RT > 0` the molar thermal energy
(with per-molecule energies, `k_B T` in its place), and let `Z > 0` be a common prefactor. For a
reorganization energy `λ` and a standard reaction free energy `ΔG°`, the Marcus barrier is
`ΔG* = (λ / 4) (1 + ΔG° / λ)²` and the rate constant is `Z exp(-ΔG* / RT)` (transmission
coefficient one, work terms neglected). Let `λ₁₁, λ₂₂ > 0` be the reorganization energies of the
self-exchange reactions of `A₁` and `A₂`, which have `ΔG° = 0` and rate constants `k₁₁, k₂₂`, and
let the cross reaction `A₁(ox) + A₂(red) → A₁(red) + A₂(ox)` have reorganization energy `λ₁₂`,
standard reaction free energy `ΔG°₁₂` (the argument `ΔG₁₂`), rate constant `k₁₂` and equilibrium
constant `K₁₂ = exp(-ΔG°₁₂ / RT)`. If `λ₁₂ = (λ₁₁ + λ₂₂) / 2`, then, with
`f₁₂ = exp((ln K₁₂)² / (4 ln(k₁₁ k₂₂ / Z²)))`,

* `k₁₂ = (k₁₁ k₂₂ K₁₂ f₁₂)^(1/2)`;
* `ln(k₁₁ k₂₂ / Z²) = -(λ₁₁ + λ₂₂) / (4 RT) < 0`;
* `f₁₂ ≤ 1`, with `f₁₂ = 1` exactly when `K₁₂ = 1`;
* at fixed `λ₁₁, λ₂₂` and `RT`, as `x = ln K₁₂` tends to `0` (that is, `ΔG°₁₂ = -RT x`),
  `ln(k₁₂ / Z) = ½ ln(k₁₁ k₂₂ / Z²) + ½ x + O(x²)`.

Sources: Bertini, Gray, Lippard and Valentine, §6.8, Eqs. 6.17, 6.22–6.24 and the cross relation
Eq. 6.26a–b (its prefactor `νₙ` written `Z` here); Marcus, Nobel Lecture (1992), p. 82, Eq. (10). -/
public theorem_wanted marcus_cross_relation {RT Z lam₁₁ lam₂₂ lam₁₂ : ℝ} (ΔG₁₂ : ℝ)
    (hRT : 0 < RT) (hZ : 0 < Z) (h₁₁ : 0 < lam₁₁) (h₂₂ : 0 < lam₂₂)
    (h₁₂ : lam₁₂ = (lam₁₁ + lam₂₂) / 2) :
    let barrier : ℝ → ℝ → ℝ := fun lam ΔG => lam / 4 * (1 + ΔG / lam) ^ 2
    let rate : ℝ → ℝ → ℝ := fun lam ΔG => Z * Real.exp (-barrier lam ΔG / RT)
    let k₁₁ := rate lam₁₁ 0
    let k₂₂ := rate lam₂₂ 0
    let k₁₂ := rate lam₁₂ ΔG₁₂
    let K₁₂ := Real.exp (-ΔG₁₂ / RT)
    let f₁₂ := Real.exp (Real.log K₁₂ ^ 2 / (4 * Real.log (k₁₁ * k₂₂ / Z ^ 2)))
    k₁₂ = Real.sqrt (k₁₁ * k₂₂ * K₁₂ * f₁₂) ∧
    Real.log (k₁₁ * k₂₂ / Z ^ 2) = -(lam₁₁ + lam₂₂) / (4 * RT) ∧
    Real.log (k₁₁ * k₂₂ / Z ^ 2) < 0 ∧
    f₁₂ ≤ 1 ∧ (f₁₂ = 1 ↔ K₁₂ = 1) ∧
    (fun x : ℝ => Real.log (rate lam₁₂ (-(RT * x)) / Z) -
        (1 / 2 * Real.log (k₁₁ * k₂₂ / Z ^ 2) + x / 2)) =O[𝓝 0] fun x => x ^ 2

end WantedExt.Chemistry.MarcusCrossRelationWanted
