/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.HawkesTimeVaryingReproduction

/-!
# Hawkes process with a time-varying reproduction number: the branching description

For the self-exciting point process of
`Domains.Biology.Epidemiology.HawkesTimeVaryingReproduction`, observed on a window `[0, T)`, with
exogenous rate `μ`, dynamic reproduction number `R` and delay density `w`, the wanted statements
are:

* `map_forget_branchingLaw`: the branching description, in which exogenous events form a Poisson
  process of rate `μ` and each event at `tⱼ` has a Poisson number of direct offspring with mean
  `R(tⱼ)` at times `tⱼ` plus independent draws from `w`, gives the events in the window the law of
  the process with conditional intensity `λ(t) = μ + ∑_{tᵢ < t} R(tᵢ) w(t - tᵢ)`.
* `posterior_cause`: given the event times, event `i` was caused by the earlier event `j` with
  probability `pᵢⱼ = R(tⱼ) w(tᵢ - tⱼ) / λ(tᵢ)` (Eq. (2) of the source) and is exogenous with
  probability `pᵢᵢ = μ / λ(tᵢ)`.

Source: A. L. Bertozzi, E. Franco, G. Mohler, M. B. Short and D. Sledge, *The challenges of
modeling and forecasting the spread of COVID-19*, Proc. Natl. Acad. Sci. USA 117 (2020)
16732–16738, https://doi.org/10.1073/pnas.2006520117, Results, section B ("Self-Exciting Branching
Process"), Eqs. (1) and (2).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace WantedExt.Biology.Epidemiology.HawkesTimeVaryingReproductionWanted

open Domains.Biology.Epidemiology.HawkesTimeVaryingReproduction

/-- **The branching description gives the same process.** On a window `[0, T)`, forgetting the
genealogies turns the law `branchingLaw p T` of the branching description, in which the exogenous
events form a Poisson process of intensity `μ` and the direct offspring of each event at `tⱼ` a
Poisson process of intensity `R(tⱼ) w(t - tⱼ)` (a Poisson number with mean `R(tⱼ)`, at times `tⱼ`
plus independent draws from `w`: Last and Penrose, *Lectures on the Poisson Process*, Proposition
3.5), into the law `windowLaw p T` of the events in `[0, T)` of the process with conditional
intensity `λ(t) = μ + ∑_{tᵢ < t} R(tᵢ) w(t - tᵢ)`.

Bertozzi, Franco, Mohler, Short and Sledge (2020), Results, section B, describe the process with
the conditional intensity of Eq. (1) as a self-exciting branching point process; the source does
not prove that the two descriptions agree. -/
theorem_wanted map_forget_branchingLaw (p : Parameters) (T : ℝ) :
    (p.branchingLaw T).map forget = p.windowLaw T

/-- **The triggering probabilities are the probabilities of the causes given the event times.**
For `n` event times `τ` and an event `i`, summing the joint density of the branching description
over the genealogies in which `i` is exogenous gives `pᵢᵢ = μ / λ(τ i)` times the joint density
`windowDensity p T τ` of the event times, and summing it over those in which the earlier event `j`
caused `i` gives `pᵢⱼ = R(τ j) w(τ i - τ j) / λ(τ i)` times it, `λ` being the conditional intensity
given the events `τ` (the sum is empty, and `pᵢⱼ = 0`, unless `j < i`). Given the event times, the
event `i` is thus exogenous with probability `pᵢᵢ` and was caused by event `j` with probability
`pᵢⱼ`.

Bertozzi, Franco, Mohler, Short and Sledge (2020), Results, section B, Eq. (2), state that `pᵢⱼ`
is the probability that event `i` was caused by event `j`; the source does not prove it, and the
probability `pᵢᵢ` of an exogenous event, which completes Eq. (2), is not in the source. -/
theorem_wanted posterior_cause (p : Parameters) (T : ℝ) {n : ℕ} (τ : Fin n → ℝ) (i : Fin n) :
    (∑ g : Genealogy n with g.cause i = none, p.branchingDensity T τ g =
        (p.backgroundProb τ i : ℝ≥0∞) * p.windowDensity T τ) ∧
      ∀ j : Fin n, ∑ g : Genealogy n with g.cause i = some j, p.branchingDensity T τ g =
        (p.triggerProb τ i j : ℝ≥0∞) * p.windowDensity T τ

end WantedExt.Biology.Epidemiology.HawkesTimeVaryingReproductionWanted
