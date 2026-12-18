/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.OpinionDrivenSISTranscriticalAtBetaStar

/-!
# Threshold and both sides of the second transcritical bifurcation

`DomainsTest.Biology.Epidemiology.OpinionDrivenSISTranscriticalAtBetaStar.threshold_and_both_sides`
derives an isolated threshold equilibrium and tests opposite branch signs, instability,
stability and attraction at the two interior half-width points of the bifurcation interval.
The positive interval width makes both parameter values distinct from the threshold.

## References

* M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
  arXiv:2410.12993, §IV-A, Theorem IV.3.
-/

namespace DomainsTest.Biology.Epidemiology.OpinionDrivenSISTranscriticalAtBetaStar

open Set Filter Topology
open Domains.Biology.Epidemiology.OpinionDrivenSIS
open MathlibExt.Analysis.ODE (IsForwardSolution IsLyapunovStable)

private theorem threshold_and_both_sides (P : Params) (hδ : 0 < P.delta) (hτ : 0 < P.tau)
    (hkx0 : 0 ≤ P.kx) (hkx : P.kx < 1 / 3) (hu0 : 0 ≤ P.u0) (hu1 : P.u0 < 1)
    (hA : 1 < P.kp + P.u0) (hβs1 : P.betaStar < 1)
    (hroots : ∃ xm xp : ℝ, xm ≤ xp ∧ P.opinionatedRoots = {xm, xp}) :
    ∃ ε > 0, ∃ r > 0, ∃ xb : ℝ → ℝ,
      (∀ z : Fin 2 → ℝ, ‖z - (P.withBeta P.betaStar).iee‖ < r →
        ((P.withBeta P.betaStar).field z = 0 ↔ z = (P.withBeta P.betaStar).iee)) ∧
      0 < xb (P.betaStar - ε / 2) ∧
      ¬ IsLyapunovStable (P.withBeta (P.betaStar - ε / 2)).field
        ((P.withBeta (P.betaStar - ε / 2)).oee (xb (P.betaStar - ε / 2))) ∧
      xb (P.betaStar + ε / 2) < 0 ∧
      IsLyapunovStable (P.withBeta (P.betaStar + ε / 2)).field
        ((P.withBeta (P.betaStar + ε / 2)).oee (xb (P.betaStar + ε / 2))) ∧
      ∃ ρ > 0, ∀ z : ℝ → Fin 2 → ℝ,
        IsForwardSolution (P.withBeta (P.betaStar + ε / 2)).field z →
        ‖z 0 - (P.withBeta (P.betaStar + ε / 2)).oee (xb (P.betaStar + ε / 2))‖ < ρ →
          Tendsto z atTop
            (𝓝 ((P.withBeta (P.betaStar + ε / 2)).oee (xb (P.betaStar + ε / 2)))) := by
  obtain ⟨ε, hε, r, hr, xb, _, hzero, hpos, hneg, hlocal⟩ :=
    WantedExt.Biology.Epidemiology.OpinionDrivenSISWanted.transcritical_at_betaStar
      P hδ hτ hkx0 hkx hu0 hu1 hA hβs1 hroots
  have hminus : P.betaStar - ε / 2 ∈ Ioo (P.betaStar - ε) P.betaStar := by
    constructor <;> linarith
  have hplus : P.betaStar + ε / 2 ∈ Ioo P.betaStar (P.betaStar + ε) := by
    constructor <;> linarith
  have hbelow := (hlocal (P.betaStar - ε / 2) ⟨hminus.1, by linarith [hminus.2]⟩).2.1
    hminus.2
  have habove := (hlocal (P.betaStar + ε / 2) ⟨by linarith [hplus.1], hplus.2⟩).2.2
    hplus.1
  refine ⟨ε, hε, r, hr, xb, ?_, hpos _ hminus, hbelow, hneg _ hplus, habove⟩
  intro z hz
  have hh := (hlocal P.betaStar ⟨by linarith, by linarith⟩).1 z hz
  simpa only [hzero, Params.oee, Params.nullclinePrevalence, Params.iee, add_zero, mul_one,
    or_self] using hh

end DomainsTest.Biology.Epidemiology.OpinionDrivenSISTranscriticalAtBetaStar
