/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.MotilitySourceSink

/-!
# The critical motility of the source–sink landscape

The global statements of the page for the dynamics of
`Domains.Biology.Ecology.MotilitySourceSink`: below the critical motility the coexistence
fixed point attracts every positive profile, above it extinction attracts every nonnegative
profile, and the two fixed points exchange stability at `ν_c`.

The algebra of the page — the fixed point, the positivity threshold, the collision at `ν_c`
and the sign of the linearization at extinction — is proved in the `Domains` module.

## References

* V. Piskovsky and N. M. Oliveira, "Bacterial motility can govern the dynamics of antibiotic
  resistance evolution", *Nature Communications* 14 (2023), 5584,
  <https://doi.org/10.1038/s41467-023-41196-8>, equations (4)–(6).
-/

open Filter Set
open scoped Topology

open Domains.Biology.Ecology.MotilitySourceSink

@[expose] public section

namespace WantedExt.Biology.Ecology.MotilitySourceSinkWanted

/-- **Below the critical motility the population persists.** Every solution whose compartments
start positive converges to the coexistence fixed point.

Source: V. Piskovsky and N. M. Oliveira, "Bacterial motility can govern the dynamics of
antibiotic resistance evolution", *Nature Communications* 14 (2023), 5584,
https://doi.org/10.1038/s41467-023-41196-8, equations (5) and (6). -/
theorem_wanted tendsto_fixedPoint_of_lt_criticalMotility {P : Parameters} (hP : Hypotheses P)
    (hν : P.ν < P.criticalMotility) {N₁ N₂ : ℝ → ℝ} (hsol : IsSolution P N₁ N₂)
    (hstart : 0 < N₁ 0 ∧ 0 < N₂ 0) :
    Tendsto N₁ atTop (𝓝 P.sourceFixedPoint) ∧ Tendsto N₂ atTop (𝓝 P.sinkFixedPoint)

/-- **Above the critical motility the population dies out.** Every nonnegative solution
converges to extinction — the "deadly motility" regime.

Source: V. Piskovsky and N. M. Oliveira, "Bacterial motility can govern the dynamics of
antibiotic resistance evolution", *Nature Communications* 14 (2023), 5584,
https://doi.org/10.1038/s41467-023-41196-8, equation (6). -/
theorem_wanted tendsto_zero_of_criticalMotility_lt {P : Parameters} (hP : Hypotheses P)
    (hν : P.criticalMotility < P.ν) {N₁ N₂ : ℝ → ℝ} (hsol : IsSolution P N₁ N₂)
    (hstart : 0 ≤ N₁ 0 ∧ 0 ≤ N₂ 0) :
    Tendsto N₁ atTop (𝓝 0) ∧ Tendsto N₂ atTop (𝓝 0)

/-- **Exchange of stability at the critical motility.** Below `ν_c` extinction does not
attract: there is a radius such that from arbitrarily small positive profiles the solution
leaves it. Together with the attraction above `ν_c` and the collision of the two fixed points
at `ν_c` (`sourceFixedPoint_eq_zero_iff`), this is the transcritical bifurcation.

Source: V. Piskovsky and N. M. Oliveira, "Bacterial motility can govern the dynamics of
antibiotic resistance evolution", *Nature Communications* 14 (2023), 5584,
https://doi.org/10.1038/s41467-023-41196-8, equation (6). -/
theorem_wanted not_tendsto_zero_of_lt_criticalMotility {P : Parameters} (hP : Hypotheses P)
    (hν : P.ν < P.criticalMotility) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ N₁ N₂ : ℝ → ℝ, IsSolution P N₁ N₂ ∧ 0 < N₁ 0 ∧ 0 < N₂ 0 ∧
        N₁ 0 < ε ∧ N₂ 0 < ε ∧ ∃ t, 0 ≤ t ∧ ρ < N₁ t

end WantedExt.Biology.Ecology.MotilitySourceSinkWanted
