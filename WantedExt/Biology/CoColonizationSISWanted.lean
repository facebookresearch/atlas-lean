/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.CoColonizationSIS
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace WantedExt.Biology.CoColonizationSISWanted

open Filter Topology Domains.Biology.Epidemiology.CoColonizationSIS

/-- The N-strain SIS model with ordered co-colonization, including same-strain pairs.
`carriage I I₂ t i` is `J_i = I_i + D_i`, with `D_i = (∑ j, (I_ij + I_ji)) / 2`,
and `colonized I I₂ t` is `T = ∑ i, I_i + ∑ i, ∑ j, I_ij`.
`IsPhysicalSolution` records the three compartment equations with force of infection
`F_i = β J_i`, equal recruitment and mortality rates `r = d`, a finite positive strain
count, nonnegative rates and compartments, positive exit rate and interaction factors,
and initial population normalization. Derivatives are two-sided, including at zero.

The aggregate equations are independent of the interaction factors. Above threshold,
the unique nonzero aggregate equilibrium is `(1 / R₀, 1 - 1 / R₀)`; each stationary
double compartment satisfies the equilibrium formula. Conditional on neutrality and
the aggregate endemic slice, total singles relax exponentially from arbitrary initial
prevalence. Initial total singles equal to `I*` give the invariant manifold, its pair
system with eigenvalues `0` and `-ξ < 0` (expressed by the determinant criterion),
exponential contrast decay, and conserved coordinates summing to one. For arbitrary
initial total singles, the three normalized strain shares converge to common
nonnegative frequencies summing to one; absent strains may have zero limiting frequency.
The lower-left pair coefficient is `-β k T*/2`, as obtained from the carriage equation.

Source: S. Madec and E. Gjini, “Predicting N-strain coexistence from co-colonization
interactions: epidemiology meets ecology and the replicator equation”, Bulletin of
Mathematical Biology 82 (2020), article 142, Section 2, model (1), and Section 3.1,
equations (2)–(9), https://doi.org/10.1007/s11538-020-00816-w. -/
theorem_wanted aggregate_and_neutral_dynamics
    (N : ℕ) (β γ d : ℝ) (K : Fin N → Fin N → ℝ)
    (S : ℝ → ℝ) (I : ℝ → Fin N → ℝ) (I₂ : ℝ → Fin N → Fin N → ℝ)
    (hphysical : IsPhysicalSolution β γ d K S I I₂) :
    let m := γ + d
    let R₀ := β / m
    let Sstar := 1 / R₀
    let Tstar := 1 - Sstar
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt S (m * (1 - S t) - β * S t * colonized I I₂ t) t ∧
      HasDerivAt (colonized I I₂) (β * S t * colonized I I₂ t - m * colonized I I₂ t) t) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ i j : Fin N,
      HasDerivAt (fun s => I₂ s i j) 0 t →
        I₂ t i j = (β / m) * I t i * K i j * carriage I I₂ t j) ∧
    (1 < R₀ →
      (0 < Tstar ∧ m * (1 - Sstar) - β * Sstar * Tstar = 0 ∧
        β * Sstar * Tstar - m * Tstar = 0) ∧
      (∀ s T : ℝ, T ≠ 0 →
        (m * (1 - s) - β * s * T = 0 ∧ β * s * T - m * T = 0) ↔
          s = Sstar ∧ T = Tstar) ∧
      ∀ k : ℝ, 0 < k → (∀ i j : Fin N, K i j = k) →
        (∀ t : ℝ, 0 ≤ t → S t = Sstar ∧ colonized I I₂ t = Tstar) →
        let a := m + β * k * Tstar
        let Istar := m * Tstar / a
        let Dstar := Tstar - Istar
        let Δ := 2 * Tstar ^ 2 - Dstar * Istar
        let ξ := a - β * k * Istar / 2
        let A : Matrix (Fin 2) (Fin 2) ℝ :=
          !![-a, m; -(β * k * Tstar / 2), β * k * Istar / 2]
        let H := fun (t : ℝ) (i : Fin N) =>
          (Istar * Tstar / Δ) * (I t i / Istar - carriage I I₂ t i / Tstar)
        let z := fun (t : ℝ) (i : Fin N) => I t i / Istar +
          (2 * Tstar ^ 2 / Δ) * (carriage I I₂ t i / Tstar - I t i / Istar)
        (0 < a ∧ 0 < Istar ∧ 0 < Dstar ∧ 0 < Δ ∧ 0 < ξ) ∧
        (∀ t : ℝ, 0 ≤ t →
          (∑ i, I t i) = Istar + Real.exp (-a * t) * ((∑ i, I 0 i) - Istar)) ∧
        (∀ eigenvalue : ℝ,
          Matrix.det (eigenvalue • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A) = 0 ↔
            eigenvalue = 0 ∨ eigenvalue = -ξ) ∧
        ((∑ i, I 0 i) = Istar →
          (∀ t : ℝ, 0 ≤ t → (∑ i, I t i) = Istar) ∧
          (∀ t : ℝ, 0 ≤ t → ∀ i : Fin N,
            HasDerivAt (fun s => I s i)
              ((A.mulVec ![I t i, carriage I I₂ t i]) 0) t ∧
            HasDerivAt (fun s => carriage I I₂ s i)
              ((A.mulVec ![I t i, carriage I I₂ t i]) 1) t) ∧
          (∀ t : ℝ, 0 ≤ t → (∑ i, z t i) = 1 ∧
            ∀ i : Fin N, z t i = z 0 i ∧ H t i = H 0 i * Real.exp (-ξ * t))) ∧
        (Tendsto (fun t : ℝ => ∑ i, I t i) atTop (𝓝 Istar) ∧
          ∃ zinf : Fin N → ℝ, (∑ i, zinf i) = 1 ∧ ∀ i : Fin N, 0 ≤ zinf i ∧
            Tendsto (fun t : ℝ => carriage I I₂ t i / Tstar) atTop (𝓝 (zinf i)) ∧
            Tendsto (fun t : ℝ => I t i / Istar) atTop (𝓝 (zinf i)) ∧
            Tendsto (fun t : ℝ => (carriage I I₂ t i - I t i) / Dstar)
              atTop (𝓝 (zinf i))))

end WantedExt.Biology.CoColonizationSISWanted
