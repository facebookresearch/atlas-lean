/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.FiniteEnsembles
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Singlet fraction of a thermally equilibrated singlet–triplet pair -/

open Filter Topology Set

namespace WantedExt.Chemistry

/-- Let `kB > 0` and `T > 0`. The conditional population `p` on the excited singlet–triplet
manifold is canonical at inverse temperature `1 / (kB * T)`. Index `0 : Fin 4` is the
nondegenerate singlet of energy `ES`; the other three indices are degenerate triplet sublevels
of energy `ET`. With the gap `Δ = ES - ET`, the singlet fraction is
`xS Δ T = 1 / (1 + 3 * exp (Δ / (kB * T)))`.

The denominator exceeds one for every real gap. At fixed positive temperature the fraction
strictly decreases with the gap; for a positive gap it strictly increases with temperature.
At zero gap it is `1 / 4`, and as the gap tends to positive infinity it tends to zero.
Its limit of one as the gap tends to negative infinity is an algebraic extension beyond the
positive-gap regime screened by the source, not a result attributed to that screening work.

Other molecular states may be populated: `p` is conditional on this manifold. Thermal
equilibrium is assumed; whether exchange is fast enough to establish it is a kinetic question
outside this statement. No radiative rate constant or numerical room-temperature usability
threshold is asserted.

Sources: R. Gómez-Bombarelli et al., *Design of efficient molecular organic light-emitting
 diodes by a high-throughput virtual screening and experimental approach*, Nature Materials 15
(2016), 1120–1127, p. 1122, Eq. 1 and the pre-equilibrium paragraph, DOI: 10.1038/nmat4717;
*Physical Chemistry* (LibreTexts), §17.2, "The Boltzmann Distribution represents a Thermally
Equilibrated Distribution", with each triplet sublevel counted as a state. -/
public theorem_wanted singletTripletEquilibrium_fraction
    (kB T ES ET : ℝ) (hkB : 0 < kB) (hT : 0 < T) (p : Fin 4 → ℝ)
    (hEquilibrium : Chemistry.FiniteEnsembles.IsCanonical p
      (fun i : Fin 4 => if i = 0 then ES else ET) (1 / (kB * T))) :
    let xS : ℝ → ℝ → ℝ := fun Δ t => 1 / (1 + 3 * Real.exp (Δ / (kB * t)))
    p 0 = xS (ES - ET) T ∧
    (∀ Δ : ℝ, 1 < 1 + 3 * Real.exp (Δ / (kB * T))) ∧
    StrictAnti (fun Δ : ℝ => xS Δ T) ∧
    (∀ Δ : ℝ, 0 < Δ → StrictMonoOn (fun t : ℝ => xS Δ t) (Ioi 0)) ∧
    xS 0 T = 1 / 4 ∧
    Tendsto (fun Δ : ℝ => xS Δ T) atTop (𝓝 0) ∧
    Tendsto (fun Δ : ℝ => xS Δ T) atBot (𝓝 1)

end WantedExt.Chemistry
