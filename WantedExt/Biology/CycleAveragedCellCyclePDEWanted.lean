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

The results of R. E. Nixson, H. M. Byrne, J. M. Pitt-Francis and P. K. Maini, "Characterising the
behaviour of a structured PDE model of the cell cycle in contrast to a corresponding ODE system",
*Bulletin of Mathematical Biology* 87 (2025), no. 7, article 93,
doi:10.1007/s11538-025-01472-8, that this graph does not prove: for the transport model, the
doubling of the population over one cycle, the periodicity of the phase proportions, and the
growth of the population at the cycle-averaged rate.

The source derives the first two from the explicit solutions it writes down for the initial data
(6), so for a general initial datum they are derived here; the third is derived here from its
population (31), growth rate (33) and average (34). The models themselves, the elementary
results, and the long-time behaviour of the comparison ODE — its growth rate (40) and its steady
phase proportion (39) — are proved in `Domains.Biology.Dynamics.CycleAveragedCellCyclePDE`.
-/

namespace WantedExt.Biology.CycleAveragedCellCyclePDEWanted

open Filter Topology Domains.Biology.Dynamics.CycleAveragedCellCyclePDE

/-- The population doubles over one cycle: `N (t + η₁) = 2 N t`. The source obtains this from the
explicit form `p φ t = 2 ^ ⌊t / η₁⌋ * p̃ φ τ` of its solutions for the initial data (6); for a
general initial datum it is derived here. -/
theorem_wanted population_doubling (p : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (v₁ u : ℝ) (p₀ : ℝ → ℝ)
    (hv : IsTwoPhaseSpeed v v₁ u) (hp : IsCellCycleSolution p v v₁ u p₀) (t : ℝ) (ht : 0 ≤ t) :
    population p (t + cycleLength v₁ u) = 2 * population p t

/-- The phase proportions, the source's (15) and (16), are periodic with the cycle length, for
every initial datum: they do not settle down to a steady state as those of the comparison ODE do.
For a general initial datum this is derived here. -/
theorem_wanted firstPhaseProportion_periodic (p : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (v₁ u : ℝ) (p₀ : ℝ → ℝ)
    (hv : IsTwoPhaseSpeed v v₁ u) (hp : IsCellCycleSolution p v v₁ u p₀) (t : ℝ) (ht : 0 ≤ t) :
    firstPhaseProportion p (t + cycleLength v₁ u) = firstPhaseProportion p t

/-- The population grows at the cycle-averaged rate: its logarithm, divided by time, tends to
`β̄`. The instantaneous growth rate (33) is periodic, not constant, and `β̄` is its average (34);
the limit is derived here. -/
theorem_wanted tendsto_log_population (p : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (v₁ u : ℝ) (p₀ : ℝ → ℝ)
    (hv : IsTwoPhaseSpeed v v₁ u) (hp : IsCellCycleSolution p v v₁ u p₀)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < population p t) :
    Tendsto (fun t => Real.log (population p t) / t) atTop (𝓝 (cycleAveragedRate v₁ u))

end WantedExt.Biology.CycleAveragedCellCyclePDEWanted
