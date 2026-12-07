/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.InformationTheory.LogSum
public import PhyslibExt.Chemistry.FiniteEnsembles

@[expose] public section

namespace WantedExt.Biology.TightlyCoupledPeriodicMotorWanted

open scoped BigOperators

/-- Generator of the periodic nearest-neighbour chain on the integer lattice.
The physical position of lattice site `z` is `d * z / N`. -/
noncomputable def motorGenerator {N : ℕ} [NeZero N] (u w : Fin N → ℝ)
    (f : ℤ → ℝ) (z : ℤ) : ℝ :=
  u (Fin.intCast z) * (f (z + 1) - f z) +
    w (Fin.intCast z) * (f (z - 1) - f z)

/-- Normalized stationary law of the internal state, with both jump directions
retained even when their destinations coincide modulo `N`. -/
def IsStationary {N : ℕ} [NeZero N] (u w p : Fin N → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
    ∀ j, p (j - 1) * u (j - 1) + p (j + 1) * w (j + 1) =
      p j * (u j + w j)

/-- Steady drift: the stationary mean of the generator applied to physical position.
A complete cycle of `N` lattice jumps has displacement `d`. -/
noncomputable def motorVelocity {N : ℕ} [NeZero N] (d : ℝ)
    (u w p : Fin N → ℝ) : ℝ :=
  ∑ j, p j * motorGenerator u w (fun z => d * (z : ℝ) / (N : ℝ)) (j : ℕ)

/-- Derrida resistance weight `r j = (1 / u j) * (1 + ∑ k ∈ [1, N - 1], ∏ i ∈ [1, k],
w (j + i) / u (j + i))`; all internal-state indices are reduced modulo `N`. -/
noncomputable def resistance {N : ℕ} [NeZero N] (u w : Fin N → ℝ)
    (j : Fin N) : ℝ :=
  (1 / u j) * (1 + ∑ k ∈ Finset.Icc 1 (N - 1),
    ∏ i ∈ Finset.Icc 1 k, w (j + Fin.ofNat N i) / u (j + Fin.ofNat N i))

/-- Normalizer expressed using the finite-system partition function at inverse
temperature one and auxiliary energies `-log rⱼ`. -/
noncomputable def resistancePartition {N : ℕ} [NeZero N] (u w : Fin N → ℝ) : ℝ :=
  Chemistry.FiniteEnsembles.partitionFunction (fun j => -Real.log (resistance u w j)) 1

/-- Cumulant generating rate of displacement for the single-state jump process:
independent forward and backward Poisson jumps of physical lengths `d` and `-d`. -/
noncomputable def singleStateCumulantRate (d u w q : ℝ) : ℝ :=
  u * (Real.exp (d * q) - 1) + w * (Real.exp (-d * q) - 1)

/-- Half the variance growth rate, obtained from the second displacement cumulant. -/
noncomputable def singleStateDiffusivity (d u w : ℝ) : ℝ :=
  deriv (deriv (singleStateCumulantRate d u w)) 0 / 2

/-- **Fisher–Kolomeisky–Derrida tightly coupled periodic stepping motor.**
Rates `u F j > 0` and `w F j > 0` on `N ≥ 1` internal states, with cycle length `d > 0`,
chemical free energy `Δμ > 0` and inverse temperature `β = (k_B T)⁻¹ > 0`, obey local
detailed balance `∏ j, u F j / w F j = exp (β * (Δμ - F * d))` at every load `F`. Then a
stationary internal law exists, and every stationary law `p` has `0 < resistance (u F) (w F) j`
for every `j`, `resistancePartition (u F) (w F) = ∑ j, resistance (u F) (w F) j > 0`,
`p j = resistance (u F) (w F) j / resistancePartition (u F) (w F)` for every `j`, and drift
`motorVelocity d (u F) (w F) p = d * (1 - exp (-β * (Δμ - F * d))) / ∑ j, resistance (u F) (w F) j`.
The stall load is `Δμ / d`: the drift is positive exactly below it, zero exactly at it and
negative exactly above it. For one internal state the drift is `d * (u F 0 - w F 0)`,
`singleStateDiffusivity d (u F 0) (w F 0) = (1 / 2) * d ^ 2 * (u F 0 + w F 0)`, the randomness
`2 * singleStateDiffusivity d (u F 0) (w F 0) / (d * motorVelocity d (u F) (w F) p)` is
`coth (β * (Δμ - F * d) / 2) > 1` below stall, and mechanical power divided by chemical power,
`F * v / (Δμ * v / d)` with `v` the drift, is `F * d / Δμ < 1` at positive sub-stall loads.
Here `coth x` is written `Real.cosh x / Real.sinh x`; the partition-function energies
are auxiliary resistance energies, not an equilibrium model for the motor.

Sources: B. Derrida, "Velocity and diffusion constant of a periodic one-dimensional
hopping model", Journal of Statistical Physics 31 (1983), 433–450, Sec. 2,
https://doi.org/10.1007/BF01019492; M. E. Fisher and A. B. Kolomeisky, "The force
exerted by a molecular motor", PNAS 96 (1999), 6597–6602, Eqs. (1)–(9), (16)–(19),
(A1)–(A2), https://doi.org/10.1073/pnas.96.12.6597. The sources do not prove the
partition-function form `resistancePartition` of the normalizer. -/
theorem_wanted tightly_coupled_periodic_motor (N : ℕ) [NeZero N]
    (d Δμ β : ℝ) (hd : 0 < d) (hΔμ : 0 < Δμ) (hβ : 0 < β)
    (u w : ℝ → Fin N → ℝ)
    (hu : ∀ F j, 0 < u F j) (hw : ∀ F j, 0 < w F j)
    (hbalance : ∀ F, (∏ j, u F j / w F j) = Real.exp (β * (Δμ - F * d))) :
    (∀ F, ∃ p : Fin N → ℝ, IsStationary (u F) (w F) p) ∧
    (∀ F (p : Fin N → ℝ), IsStationary (u F) (w F) p →
      (∀ j, 0 < resistance (u F) (w F) j) ∧
      resistancePartition (u F) (w F) = ∑ j, resistance (u F) (w F) j ∧
      (∀ j, p j = resistance (u F) (w F) j / resistancePartition (u F) (w F)) ∧
      0 < ∑ j, resistance (u F) (w F) j ∧
      motorVelocity d (u F) (w F) p =
        d * (1 - Real.exp (-β * (Δμ - F * d))) / (∑ j, resistance (u F) (w F) j) ∧
      (0 < motorVelocity d (u F) (w F) p ↔ F < Δμ / d) ∧
      (motorVelocity d (u F) (w F) p = 0 ↔ F = Δμ / d) ∧
      (motorVelocity d (u F) (w F) p < 0 ↔ Δμ / d < F)) ∧
    (∀ p : Fin N → ℝ, IsStationary (u (Δμ / d)) (w (Δμ / d)) p →
      motorVelocity d (u (Δμ / d)) (w (Δμ / d)) p = 0) ∧
    (N = 1 → ∀ F (p : Fin N → ℝ), IsStationary (u F) (w F) p →
      motorVelocity d (u F) (w F) p = d * (u F 0 - w F 0) ∧
      singleStateDiffusivity d (u F 0) (w F 0) = (1 / 2) * d ^ 2 * (u F 0 + w F 0) ∧
      (F < Δμ / d →
        2 * singleStateDiffusivity d (u F 0) (w F 0) / (d * motorVelocity d (u F) (w F) p) =
          Real.cosh (β * (Δμ - F * d) / 2) / Real.sinh (β * (Δμ - F * d) / 2) ∧
        1 < 2 * singleStateDiffusivity d (u F 0) (w F 0) /
          (d * motorVelocity d (u F) (w F) p)) ∧
      (0 < F → F < Δμ / d →
        F * motorVelocity d (u F) (w F) p / (Δμ * motorVelocity d (u F) (w F) p / d) =
          F * d / Δμ ∧ F * d / Δμ < 1))

end WantedExt.Biology.TightlyCoupledPeriodicMotorWanted
