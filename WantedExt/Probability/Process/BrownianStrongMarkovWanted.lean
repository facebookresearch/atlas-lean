/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Process.Stopping
public import MathlibExt.Probability.BrownianHittingTime
public import MathlibExt.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs

/-!
# Wanted: the strong Markov property of Brownian motion

The remaining statement, `IsBrownianReal.strongMarkov`, concerns a Brownian motion with
continuous paths and measurable coordinates. At a stopping time of its natural filtration,
conditional on the stopping time being finite, the restarted process is Brownian and is
independent of the past.

This module also re-exports three proved results. `IsBrownianReal.reflection_principle` and
`IsBrownianReal.map_iSup_eq_map_abs` are proved in
`MathlibExt.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs`;
`IsBrownianReal.measure_hitting_le` is proved in `MathlibExt.Probability.BrownianHittingTime`.

## References

* J.-F. Le Gall, *Intégration, Probabilités et Processus Aléatoires* (ENS lecture notes),
  Théorème 14.5.1.
* J.-F. Le Gall, *Brownian Motion, Martingales, and Stochastic Calculus*, Graduate Texts in
  Mathematics 274, Springer, 2016, Chapter 2,
  section "The strong Markov property of Brownian motion".
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace MathlibExt.Probability.BrownianStrongMarkovWanted

/-- **Strong Markov property of Brownian motion.** Let `B` be a Brownian motion with continuous
paths and measurable coordinates, and `T` a stopping time of its natural filtration with
`P(T < ∞) > 0`. Conditionally on `{T < ∞}`, the process `B^{(T)}_t = B_{T + t} - B_T` is a
Brownian motion independent of the σ-algebra `F_T` of events prior to `T` (Le Gall, ENS notes
*Intégration, Probabilités et Processus Aléatoires*, Théorème 14.5.1; Le Gall, GTM 274,
Chapter 2, section "The strong Markov property of Brownian motion"). -/
theorem_wanted IsBrownianReal.strongMarkov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous fun t ↦ B t ω) {T : Ω → WithTop ℝ≥0}
    (hT : IsStoppingTime (Filtration.natural B fun t ↦ (hBm t).stronglyMeasurable) T)
    (hfin : P {ω | T ω ≠ ⊤} ≠ 0) :
    IsBrownianReal (fun t ω ↦ B ((T ω).untopA + t) ω - B (T ω).untopA ω)
        (P[|{ω | T ω ≠ ⊤}]) ∧
      Indep (MeasurableSpace.comap
          (fun ω (t : ℝ≥0) ↦ B ((T ω).untopA + t) ω - B (T ω).untopA ω) inferInstance)
        hT.measurableSpace (P[|{ω | T ω ≠ ⊤}])

end MathlibExt.Probability.BrownianStrongMarkovWanted
