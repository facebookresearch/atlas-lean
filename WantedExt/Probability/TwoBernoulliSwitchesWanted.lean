/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Configuration.CylinderDeriv
public import MathlibExt.Probability.Statistics.Identifiability

/-! # Identifying independent Bernoulli switches from a light and an augmented record -/

open MeasureTheory
open MathlibExt.Probability.Statistics
open scoped NNReal

namespace WantedExt.Probability.TwoBernoulliSwitches

/-- The two switch success probabilities, each in `[0, 1]`. -/
public abbrev Parameters := {p : ℝ≥0 // p ≤ 1} × {q : ℝ≥0 // q ≤ 1}

/-- The law of the light `Y = AB` under independent Bernoulli switches. -/
public noncomputable def lightLaw (θ : Parameters) : Measure Bool :=
  ((StatMech.bernoulliMeasure θ.1.1 θ.1.2).prod
    (StatMech.bernoulliMeasure θ.2.1 θ.2.2)).map
      (fun s : Bool × Bool => s.1 && s.2)

/-- The law of the augmented record `(A, AB)` under independent Bernoulli switches. -/
public noncomputable def recordLaw (θ : Parameters) : Measure (Bool × Bool) :=
  ((StatMech.bernoulliMeasure θ.1.1 θ.1.2).prod
    (StatMech.bernoulliMeasure θ.2.1 θ.2.2)).map
      (fun s : Bool × Bool => (s.1, s.1 && s.2))

/-- **One light, two switches.** For independent Bernoulli switches with probabilities
`p, q ∈ [0, 1]`, observing `Y = AB` identifies exactly the product `pq`: two light laws
are equal if and only if their products agree. Observing `(A, Y)` identifies `p` everywhere
and both probabilities when `p > 0`. At `p = 0`, the record has the constant law `(false, false)`
for every `q`. Here `false` and `true` represent `0` and `1`, and independence is encoded by
the product of the two Bernoulli marginals in `lightLaw` and `recordLaw`.

Sources: Durham University, [*Probability 1*, Chapter 3][durham], §§3.1 and 3.3 (conditional
probability with positive conditioning mass and independence); University of Western Ontario,
[*Statistics 3858*, Chapter 8][uwo], Definitions 1 and 2 (statistical models and identifiability);
Diana Cole, [*Identifiability*][cole], §§1.1 and 1.3–1.4, slides 5 and 8–10 (product
parameterization). The switch laws follow by grouping the four binary cells.

[durham]: https://maths.dur.ac.uk/users/clare.wallace/Prob1/03-conditional.html#sec-secconditional
[uwo]: https://www.stats.uwo.ca/faculty/kulperger/SS3858/Handouts/Ch8-StatModels.pdf#page=1
[cole]: https://www.kent.ac.uk/smsas/personal/djc24/DianaCole_Identifiability_Mexico2017.pdf#page=5 -/
public theorem_wanted twoBernoulliSwitches_identification :
    (∀ θ θ' : Parameters,
      lightLaw θ = lightLaw θ' ↔ θ.1.1 * θ.2.1 = θ'.1.1 * θ'.2.1) ∧
    IsIdentifiedBy recordLaw (fun θ => (θ.1.1 : ℝ)) ∧
    (∀ θ θ' : Parameters, 0 < θ.1.1 → recordLaw θ = recordLaw θ' → θ = θ') ∧
    (∀ q : {q : ℝ≥0 // q ≤ 1},
      recordLaw (⟨0, zero_le_one⟩, q) = Measure.dirac (false, false))

end WantedExt.Probability.TwoBernoulliSwitches
