/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.PotentialOutcomes

/-!
# Instrument validity in the local average treatment effect model

In a potential-outcomes model with a binary instrument $Z$ and a binary treatment, an instrument
is valid when three conditions hold: exclusion, $Y(1, d) = Y(0, d)$ almost surely for each
treatment $d$; random assignment, $Z$ independent of all potential treatments and potential
outcomes; and monotonicity, $D(0) \le D(1)$ almost surely. `iv_validity` is this conjunction,
for outcomes in a Borel set $\mathcal Y \subseteq \mathbb R$ and an instrument with
$0 < \Pr(Z = 1) < 1$.

## Implementation notes

* The proposition is the conjunction itself, so its characterization holds by `Iff.rfl`. The
  probability measure, the outcome domain, its measurability and the nondegeneracy of the
  instrument describe the model's setting; the definition does not use them.
* The name `iv_validity` is kept from the wanted statement this module realizes, so the
  definition linter's underscore check is switched off for it.
* Exclusion and monotonicity are required almost surely, as in the source. The predicates
  `PotentialOutcomes.Exclusion` and `PotentialOutcomes.Monotonicity` require them for every
  unit, so they imply the almost-sure forms.

## References

* [T. Kitagawa, *A test for instrument validity*][kitagawa2015test] (not read; unverified).
* [T. Kitagawa, *A test for instrument validity* (author's version of June 2015, Section 1, the
  assumption of IV validity for binary $Z$, and footnote 1)][kitagawa2015testauthor].
-/

@[expose] public section

namespace WantedExt.Economics.InstrumentValidityWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization

/-- IV validity in the local average treatment effect model with binary instrument and treatment,
a Borel outcome domain, and nondegenerate instrument assignment. The defining conditions are
almost-sure exclusion for each treatment, joint independence of the instrument from all potential
treatments and outcomes, and almost-sure monotonicity. Treatment relevance is not required.
The common outcome `Y_d` can be represented by `M.outcome false d`, with almost-sure equality to
`M.outcome true d`.

Source: T. Kitagawa, "A test for instrument validity", Econometrica 83(5), 2043–2063 (2015),
Section 1 ("IV validity for binary Z") and footnote 2, https://doi.org/10.3982/ECTA11974. -/
@[nolint defsWithUnderscore]
def iv_validity (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : PotentialOutcomes Ω)
    (𝒴 : Set ℝ) (h𝒴 : MeasurableSet 𝒴)
    (hY : ∀ (z d : Bool) (ω : Ω), M.outcome z d ω ∈ 𝒴)
    (hZ_pos : 0 < μ (M.instrument ⁻¹' {true}))
    (hZ_lt_one : μ (M.instrument ⁻¹' {true}) < 1) :
    {valid : Prop // valid ↔
      (∀ d : Bool, ∀ᵐ ω ∂μ, M.outcome true d ω = M.outcome false d ω) ∧
      M.Independence μ ∧
      (∀ᵐ ω ∂μ, M.treatment false ω ≤ M.treatment true ω)} :=
  ⟨_, have _ : IsProbabilityMeasure μ := inferInstance
    have _ := h𝒴; have _ := hY; have _ := hZ_pos; have _ := hZ_lt_one; Iff.rfl⟩

end WantedExt.Economics.InstrumentValidityWanted
