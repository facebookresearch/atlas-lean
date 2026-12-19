/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.MarkedSiteClocks

/-! # Path law of finite interacting particle systems -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace ProbabilityTheory.FiniteParticleSystem

variable {Site State : Type*} [Fintype Site] [DecidableEq Site] [Fintype State] [LinearOrder State]
variable [Nonempty State] [MeasurableSpace (Site → State)] [DiscreteMeasurableSpace (Site → State)]

/-- **Poisson construction of a finite interacting particle system.** Given nonnegative
single-site rates and a positive bound `c` on the sum of outgoing rates at any site, run
independent Poisson clocks of rate `c` with independent uniform marks. For any initial law,
independent of the clocks and marks, a measurable path exists and is almost surely given
by chronological composition of the rings at every time. The process has the canonical
finite-chain path law for the single-site generator, under the same initial law.

Right continuity and existence of left limits are expressed as local constancy on right
and left intervals, appropriate for the finite discrete state space. When all rates for
actual state changes are zero, the path is constant, including when there are no sites.

Source: J. M. Swart, *A Course in Interacting Particle Systems*, arXiv:1703.10007v1,
§2.3, Proposition 2.5 (finite random-map construction); T. M. Liggett, *Interacting
Particle Systems*, Springer, 1985 (graphical construction). -/
theorem_wanted markedSiteClocks_pathLaw (rate : Site → (Site → State) → State → ℝ)
    (hRate : ∀ x η s, s ≠ η x → 0 ≤ rate x η s) (c : ℝ) (hc : 0 < c)
    (hBound : ∀ x η, ∑ s ∈ univ.erase (η x), rate x η s ≤ c)
    (ν : Measure (Site → State)) [IsProbabilityMeasure ν] :
    ∃ hQ : IsRateMatrix (rateMatrix rate),
      ∃ X : ((Site → State) × ClockInput Site) → ℝ≥0 → (Site → State),
        Measurable X ∧
        (∀ᵐ w ∂(ν.prod (clockLaw Site c hc)),
          (∀ t : ℝ≥0, ∃ rings : List (Site × ℕ), RingsThrough w.2 t rings ∧
            X w t = runRings rate c w.2 w.1 rings) ∧
          (∀ t : ℝ≥0, ∃ b > t, ∀ s ∈ Set.Ico t b, X w s = X w t) ∧
          (∀ t : ℝ≥0, 0 < t → ∃ a < t, ∃ z : Site → State, ∀ s ∈ Set.Ioo a t, X w s = z) ∧
          ((∀ x η s, s ≠ η x → rate x η s = 0) → ∀ t, X w t = w.1)) ∧
        (ν.prod (clockLaw Site c hc)).map X =
          (ν.prod (ctmcInputMeasure hQ)).map (fun w => ctmcPath (rateMatrix rate) w.1 w.2)

end ProbabilityTheory.FiniteParticleSystem
