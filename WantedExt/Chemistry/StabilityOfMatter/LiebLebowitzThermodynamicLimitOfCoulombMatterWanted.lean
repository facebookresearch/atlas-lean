/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-! # Lieb–Lebowitz thermodynamic limit of quantum Coulomb matter -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

open Filter Topology

/-- Volume `(4/3) π r³` of a ball of radius `r` in `ℝ³`. -/
noncomputable def ballVolume (r : ℝ) : ℝ := 4 / 3 * Real.pi * r ^ 3

/-- `E = E(Λ, n)` for the ball `Λ = {y : |y - c| < r}`: `n` nuclei of charge `Z`, mass `M`, `qN`
spin states and statistics `nucFermionic`, with `N = n Z` electrons (`q` spin states,
fermions); full Coulomb energy, Dirichlet conditions on `Λ` (test functions supported in
`Λ^{N+n}`, a form core of the Friedrichs extension). One spin alphabet `Fin (max q qN)` is used,
with electron spins restricted to `< q` and nuclear spins to `< qN`. -/
def IsCoulombMatterGroundEnergy (q Z : ℕ) (M : ℝ) (qN : ℕ) (nucFermionic : Bool)
    (c : Fin 3 → ℝ) (r : ℝ) (n : ℕ) (E : ℝ) : Prop :=
  IsGroundStateEnergy
    (fun φ : SpinWaveFn (n * Z + n) (max q qN) => IsTestFunction φ ∧
      (∀ σ, tsupport (φ σ) ⊆ {x | ∀ i, euclidDist (x i) c < r}) ∧
      (∀ σ x, (∃ i, (Fin.append (fun _ : Fin (n * Z) => q) (fun _ : Fin n => qN) i) ≤ (σ i : ℕ)) →
        φ σ x = 0) ∧
      IsExchangeSymmetric (Fin.append (fun _ : Fin (n * Z) => true) (fun _ : Fin n => false))
        (fun b => b || nucFermionic) φ)
    (moleculeAction (n * Z) n (fun _ => M) (fun _ => (Z : ℝ))) E

/-- **Thermodynamic limit.** Hartree units; `q ≥ 1` electron spin states, nuclear charge
`Z ≥ 1`, nuclear mass `M > 0`, nuclear statistics with `qN ≥ 1` spin states. There is a convex
`e` on `(0, ∞)` such that for every `ρ > 0`, every sequence of balls of radii `rⱼ → ∞` and
nuclear numbers `nⱼ ≥ 1` with `nⱼ / |Λⱼ| → ρ`, the neutral ground state energies satisfy
`E(Λⱼ, nⱼ) / |Λⱼ| → e(ρ)`.

Sources: E. H. Lieb and J. L. Lebowitz, The constitution of matter, Adv. Math. 9 (1972),
316–398, https://doi.org/10.1016/0001-8708(72)90023-0; E. H. Lieb and R. Seiringer, The
Stability of Matter in Quantum Mechanics, Cambridge University Press, 2009,
https://doi.org/10.1017/cbo9780511819681. -/
public theorem_wanted liebLebowitz_thermodynamicLimit :
    ∀ (q Z : ℕ) (M : ℝ) (qN : ℕ) (nucFermionic : Bool), 1 ≤ q → 1 ≤ Z → 0 < M → 1 ≤ qN →
      ∃ e : ℝ → ℝ, ConvexOn ℝ (Set.Ioi 0) e ∧ ∀ ρ : ℝ, 0 < ρ →
        ∀ (c : ℕ → Fin 3 → ℝ) (r : ℕ → ℝ) (n : ℕ → ℕ), (∀ j, 0 < r j) →
          Tendsto r atTop atTop → (∀ j, 1 ≤ n j) →
          Tendsto (fun j => (n j : ℝ) / ballVolume (r j)) atTop (𝓝 ρ) →
          ∃ E : ℕ → ℝ,
            (∀ j, IsCoulombMatterGroundEnergy q Z M qN nucFermionic (c j) (r j) (n j) (E j)) ∧
            Tendsto (fun j => E j / ballVolume (r j)) atTop (𝓝 (e ρ))

end WantedExt.Chemistry.StabilityOfMatter
