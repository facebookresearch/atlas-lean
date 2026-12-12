/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.Survival.IdentifiableHazardContinuous

@[expose] public section

namespace WantedExt.Biology.FixedHorizonEventStatusWanted

open MathlibExt.Probability.Statistics.CountingProcess.ContinuousTime

/-- **Fixed-horizon event status from right-censored follow-up.**
For a nonnegative horizon `h`, first-event time `T`, and observation-end time `C`
measured from a common origin, classify the observation `censoredObsMap (T, C)`.
Write its time and flag as `U` and `δ`; the imported map gives `U = min T C`
and `δ = decide (T ≤ C)`, so an event wins a tie.

The classifier returns `some true` (Yes) exactly when `U ≤ h` and `δ = true`,
`some false` (No) exactly when `h < U` or `U = h` and `δ = false`, and
`none` (Unknown) exactly when `U < h` and `δ = false`.
Yes entails `T ≤ h`; No entails `h < T`, meaning event-free through `h`.
For Unknown, the same observation and censoring time are compatible with
nonnegative first-event times both by and beyond `h`. Thus `none` records
missing information about the binary endpoint `T ≤ h`, whose probability is
the estimand, rather than a third biological outcome.

Sources: Penn State, STAT 509 §5.2, “Special Considerations for Event Times”
(https://online.stat.psu.edu/stat509/lesson/5/5.2), and §11.5,
“Safety and Efficacy (Phase II) Studies: Survival Analysis”
(https://online.stat.psu.edu/stat509/lesson/11/11.5).
The equality cases follow from the specified event-wins-ties flag. -/
public def_wanted fixedHorizonEventStatus :
    { classify : ℝ → (ℝ × Bool) → Option Bool //
      ∀ (h T C : ℝ) (hh : 0 ≤ h) (hT : 0 ≤ T) (hC : 0 ≤ C),
        let obs := censoredObsMap (T, C)
        (classify h obs = some true ↔ obs.1 ≤ h ∧ obs.2 = true) ∧
        (classify h obs = some false ↔ h < obs.1 ∨ obs.1 = h ∧ obs.2 = false) ∧
        (classify h obs = none ↔ obs.1 < h ∧ obs.2 = false) ∧
        (classify h obs = some true → T ≤ h) ∧
        (classify h obs = some false → h < T) ∧
        (classify h obs = none →
          ∃ tYes tNo : ℝ, 0 ≤ tYes ∧ 0 ≤ tNo ∧
            censoredObsMap (tYes, C) = obs ∧ censoredObsMap (tNo, C) = obs ∧
            tYes ≤ h ∧ h < tNo) }

end WantedExt.Biology.FixedHorizonEventStatusWanted
