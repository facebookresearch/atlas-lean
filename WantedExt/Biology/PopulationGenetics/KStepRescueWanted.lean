/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.KStepRescue
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic

/-!
# Establishment and rescue probabilities of a doomed lineage in the diffusion approximation

In the diffusion approximation of the demography of Osmond, Otto and Martin (2020), a lineage of
a genotype with growth rate `m` is Feller's branching diffusion `Z` with generator
`x f''(x) / 2 + m x f'(x)`, started at `1`, and it produces rescue genotypes at rate `Λ` per
unit of mass:

* `feller_establishment_and_rescue`: the lineage establishes (never goes extinct) with the
  probability `p_est(m)` of Eq. 4 (exact for the diffusion, with `1 - e^{-2m}` for `m > 0`), and
  the probability that it produces a rescue genotype before going extinct, given that it goes
  extinct, is `p(m, Λ)` of Eq. 3: the rescue events are the points of a Poisson process of
  intensity `Λ Z_t`, the first of which occurs at the first time `t` with `Λ ∫₀ᵗ Z ≥ E` for an
  independent exponential variable `E` of rate `1`.

## Modelling choices

* The conditioning on extinction is expressed as `P (extinct ∧ rescue) = P (extinct) · p(m, Λ)`.
  For `m > 0` the conditioned process is Feller's diffusion with growth rate `-m`, which is why
  `p(m, Λ)` depends on `|m|` (Maruyama and Kimura 1974, as cited by the source).
* The offspring variance of the diffusion approximation is `1` (Poisson offspring), which gives
  the generator `x f'' / 2 + m x f'`, that of `MathlibExt.Probability.FellerBranchingDiffusion`
  (`b x f'' + r x f'`) with `b = 1/2` and `r = m`; the source's Eq. 3 and Eq. 4 correspond to it.

## References

* M. M. Osmond, S. P. Otto and G. Martin, *Genetic paths to evolutionary rescue and the
  distribution of fitness effects along them*, Genetics 214 (2020), 493–510,
  <https://doi.org/10.1534/genetics.119.302890>; read as the PMC copy PMC7017017 (published online
  December 2019): Eqs. (3) and (4), taken from Martin et al. (2013), equation S1.5.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.KStepRescueWanted

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open Domains.Biology.PopulationGenetics.KStepRescue

/-- **Establishment and rescue of a doomed lineage.** Let `Z` be Feller's branching diffusion with
growth rate `m` started at `1` (`IsFellerProcess`), `Λ ≥ 0`, and `E` an exponential variable of
rate `1` independent of `Z`; the lineage produces a rescue genotype when `E ≤ Λ ∫₀^∞ Z_t dt`.
Then the probability that `Z` never hits `0` is `p_est(m)` (`establishmentProb`), the paths that
hit `0` have a finite integral, and the probability that the lineage hits `0` and produces a
rescue genotype is the probability that it hits `0` times `p(m, Λ)` (`rescueProb`).

Source: Osmond, Otto and Martin (2020), Eqs. 3 and 4, which they take from Martin et al. (2013,
equation S1.5; cf. Iwasa et al. 2004a, equation A.3) and from the diffusion approximation of the
demography; the statement here is the exact form for the diffusion behind their approximations. -/
theorem_wanted feller_establishment_and_rescue {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (m Λ : ℝ) (hΛ : 0 ≤ Λ) (Z : ℝ≥0 → Ω → ℝ)
    (hZ : IsFellerProcess m 1 P Z) (E : Ω → ℝ) (hE : P.map E = expMeasure 1)
    (hind : IndepFun E (fun w t => Z t w) P) :
    P {w | ∀ t, 0 < Z t w} = ENNReal.ofReal (establishmentProb m) ∧
    (∀ᵐ w ∂P, (∃ t, Z t w = 0) →
      IntegrableOn (fun t : ℝ => Z t.toNNReal w) (Ioi 0)) ∧
    P {w | (∃ t, Z t w = 0) ∧ E w ≤ Λ * ∫ t in Ioi (0 : ℝ), Z t.toNNReal w} =
      P {w | ∃ t, Z t w = 0} * ENNReal.ofReal (rescueProb m Λ)

end WantedExt.Biology.PopulationGenetics.KStepRescueWanted
