/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.CycleAveragedCellCyclePDE

@[expose] public section

/-!
# Cycle-averaged growth of a phase-structured cell-cycle PDE

The results of R. E. Nixson, H. M. Byrne, J. M. Pitt-Francis and P. K. Maini,
"Characterising the behaviour of a structured PDE model of the cell cycle in contrast to a
corresponding ODE system", *Bulletin of Mathematical Biology* 87 (2025), no. 7, article 93,
doi:10.1007/s11538-025-01472-8, that this graph does not prove: the doubling of the population
over one cycle and the periodicity of the phase proportions for the transport model, the growth
of its population at the cycle-averaged rate, and the long-time growth rate and phase proportion
of the comparison two-compartment ODE.

The source derives the first two from the explicit solutions it writes down for the initial data
(6), so for a general initial datum they are derived here; the third is derived here from its
growth rate (31) and average (34), and the last two are its (39) and (40). The models themselves,
and the elementary results, are in `Domains.Biology.Dynamics.CycleAveragedCellCyclePDE`. The two
ODE limits are elementary facts about a 2×2 linear system, but proving them needs the explicit
solution of that system, which this graph does not have, so they are left wanted here.
-/

namespace WantedExt.Biology.CycleAveragedCellCyclePDEWanted

open Filter Topology Domains.Biology.Dynamics.CycleAveragedCellCyclePDE

/-- The population doubles over one cycle: `N (t + η₁) = 2 N t`. The source obtains this from the
explicit form `p φ t = 2 ^ ⌊t / η₁⌋ * p̃ φ τ` of its solutions for the initial data (6); for a
general initial datum it is derived here. -/
proof_wanted population_doubling (p : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (v₁ u : ℝ) (p₀ : ℝ → ℝ)
    (hv : IsTwoPhaseSpeed v v₁ u) (hp : IsCellCycleSolution p v v₁ u p₀) (t : ℝ) (ht : 0 ≤ t) :
    population p (t + cycleLength v₁ u) = 2 * population p t

/-- The phase proportions, the source's (15) and (16), are periodic with the cycle length, for
every initial datum: they do not settle down to a steady state as those of the comparison ODE do.
For a general initial datum this is derived here. -/
proof_wanted firstPhaseProportion_periodic (p : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (v₁ u : ℝ) (p₀ : ℝ → ℝ)
    (hv : IsTwoPhaseSpeed v v₁ u) (hp : IsCellCycleSolution p v v₁ u p₀) (t : ℝ) (ht : 0 ≤ t) :
    firstPhaseProportion p (t + cycleLength v₁ u) = firstPhaseProportion p t

/-- The population grows at the cycle-averaged rate: its logarithm, divided by time, tends to
`β̄`. The instantaneous growth rate (31) is periodic, not constant, and `β̄` is its average (34);
the limit is derived here. -/
proof_wanted tendsto_log_population (p : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (v₁ u : ℝ) (p₀ : ℝ → ℝ)
    (hv : IsTwoPhaseSpeed v v₁ u) (hp : IsCellCycleSolution p v v₁ u p₀)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < population p t) :
    Tendsto (fun t => Real.log (population p t) / t) atTop (𝓝 (cycleAveragedRate v₁ u))

/-- The ODE population grows at the dominant eigenvalue (40), unlike the transport model, whose
growth rate oscillates about its average. The nonnegative initial compartments of the source's
(36) are part of `IsTwoCompartmentSolution`: without them the decaying mode is a counterexample. -/
proof_wanted tendsto_log_twoCompartment (G₁ G₂ : ℝ → ℝ) (k₁ k₂ : ℝ)
    (h : IsTwoCompartmentSolution G₁ G₂ k₁ k₂) :
    Tendsto (fun t => Real.log (G₁ t + G₂ t) / t) atTop (𝓝 (dominantEigenvalue k₁ k₂))

/-- The second-compartment proportion of the ODE converges to the source's steady value (39),
`λ₊ / k₂`, for every admissible initial condition, which is the behaviour the transport model does
not have. -/
proof_wanted tendsto_twoCompartment_proportion (G₁ G₂ : ℝ → ℝ) (k₁ k₂ : ℝ)
    (h : IsTwoCompartmentSolution G₁ G₂ k₁ k₂) :
    Tendsto (fun t => G₂ t / (G₁ t + G₂ t)) atTop (𝓝 (dominantEigenvalue k₁ k₂ / k₂))

end WantedExt.Biology.CycleAveragedCellCyclePDEWanted
