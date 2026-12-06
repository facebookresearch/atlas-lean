/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.EvolutionaryRescue

@[expose] public section

namespace WantedExt.Biology.MutantFixationWanted

open Filter Topology Set MeasureTheory
open Domains.Biology.PopulationGenetics.EvolutionaryRescue
open MathlibExt.Probability.InhomogeneousLinearBirthDeath (IsForwardSolution)

/-- **Fixation probability of a mutant under time-varying birth and death rates.**
In the rare-mutant linear birth–death approximation, a single mutant introduced at
`t₀ ≥ 0` has per-capita birth rate
`M.mutantBirthRate t = M.fM t * (1 - M.NW t / M.K)` and death rate `M.gM`.
For its state probabilities `P`, the nonextinction probability
`lim (1 - P t 0)` is `1 / (1 + gM * ∫ exp (rho t₀ t))`, where
`rho t₀ t = ∫ u in t₀..t, (gM - fM u * (1 - NW u / K))`.
If wild-type fitness tends to zero and `gW > 0`, then `NW` tends to zero;
for constant mutant fitness `c > gM`, this fixation probability tends to `1 - gM / c`
as the introduction time tends to infinity.

The reused `Model` assumes `K > 0`, nonnegative fitnesses and death rates,
continuous fitnesses on `[0, ∞)`, `0 < NW 0 ≤ K`, and the wild-type ODE
`NW' = (fW * (1 - NW / K) - gW) * NW`. Continuity is the sufficient regularity
condition for the source's continuously varying fitnesses and master equation.
`IsForwardSolution` specifies that master equation, initial state one, and
state probabilities in `[0, 1]`; nonextinction has the source's meaning
`1 - lim P t 0`. The outer integral is extended nonnegative: a divergent integral
with `gM > 0` gives probability zero, while `gM = 0` gives probability one.
The Hill-function wild-type fitness is an example, not a restriction.

Source: L. Marrec and A.-F. Bitbol, "Adapt or Perish: Evolutionary Rescue in a
Gradually Deteriorating Environment", Genetics (2020), Equations (1), (3)–(5),
Results, "Fixation probability of mutants: on the importance of good timing";
Supporting Information, Sections 1, 2.2 and 7.1.1, Equation (S18).
https://doi.org/10.1534/genetics.120.303624;
https://arxiv.org/abs/2005.01625v2. -/
theorem_wanted fixation_probability (M : Model) :
    (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ P : ℝ → ℕ → ℝ,
      IsForwardSolution M.mutantBirthRate (fun _ => M.gM) t₀ P →
      Tendsto (fun t => 1 - P t 0) atTop
        (𝓝 (((1 + ENNReal.ofReal M.gM *
          ∫⁻ t in Ioi t₀, ENNReal.ofReal (Real.exp (M.rho t₀ t)))⁻¹).toReal))) ∧
    (∀ c : ℝ, M.gM < c → (∀ t : ℝ, 0 ≤ t → M.fM t = c) →
      Tendsto M.fW atTop (𝓝 0) → 0 < M.gW →
      Tendsto M.NW atTop (𝓝 0) ∧
        Tendsto (fun t₀ => ((1 + ENNReal.ofReal M.gM *
          ∫⁻ t in Ioi t₀, ENNReal.ofReal (Real.exp (M.rho t₀ t)))⁻¹).toReal)
          atTop (𝓝 (1 - M.gM / c)))

end WantedExt.Biology.MutantFixationWanted
