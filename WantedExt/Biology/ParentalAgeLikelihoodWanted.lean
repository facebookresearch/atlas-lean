/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.GenerationTimeMutationRatios
public import Domains.Biology.StatisticalGenetics.PhasedDeNovoMutations
public import Mathlib.Order.Filter.Extr

/-! # Parental-age likelihood for partially phased de novo mutations -/

@[expose] public section

namespace WantedExt.Biology.ParentalAgeLikelihoodWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.PopulationGenetics.GenerationTimeMutationRatios
open Domains.Biology.StatisticalGenetics.PhasedDeNovoMutations
open scoped NNReal unitInterval

/-- The origin-blind phasing factor `p ^ (yM + yP) * (1 - p) ^ yU / (yM ! * yP ! * yU !)` of the
phased maternal, phased paternal and unphased counts `yM`, `yP`, `yU` at phasing probability `p`. -/
noncomputable def phasingFactor (p : I) (yM yP yU : ℕ) : ℝ :=
  (p : ℝ) ^ (yM + yP) * (1 - (p : ℝ)) ^ yU /
    ((yM.factorial : ℝ) * (yP.factorial : ℝ) * (yU.factorial : ℝ))

/-- The mutation factor `lamM ^ yM * lamP ^ yP * (lamM + lamP) ^ yU * exp (-(lamM + lamP))` of the
counts `yM`, `yP`, `yU` at maternal and paternal means `lamM`, `lamP`. -/
noncomputable def mutationFactor (lamM lamP : ℝ) (yM yP yU : ℕ) : ℝ :=
  lamM ^ yM * lamP ^ yP * (lamM + lamP) ^ yU * Real.exp (-(lamM + lamP))

/-- Strictly positive evaluated means, the domain used for the ordinary log-likelihood. -/
def PositiveRates {n : ℕ} (e : ParentalAgeEffects) (gM gP : Fin n → ℝ) : Prop :=
  ∀ i, 0 < maternalMean e (gM i) ∧ 0 < paternalMean e (gP i)

/-- Product of the individual observation likelihoods over the finite proband sample. -/
noncomputable def likelihood {n : ℕ} (e : ParentalAgeEffects) (gM gP : Fin n → ℝ)
    (p : Fin n → I) (yM yP yU : Fin n → ℕ) : ℝ :=
  ∏ i, phasingFactor (p i) (yM i) (yP i) (yU i) *
    mutationFactor (maternalMean e (gM i)) (paternalMean e (gP i))
      (yM i) (yP i) (yU i)

/-- The mutation-parameter log-likelihood with parameter-independent terms removed. -/
noncomputable def reducedLogLikelihood {n : ℕ} (e : ParentalAgeEffects) (gM gP : Fin n → ℝ)
    (yM yP yU : Fin n → ℕ) : ℝ :=
  ∑ i, ((yM i : ℝ) * Real.log (maternalMean e (gM i)) +
    (yP i : ℝ) * Real.log (paternalMean e (gP i)) +
    (yU i : ℝ) * Real.log
      (maternalMean e (gM i) + paternalMean e (gP i)) -
    (maternalMean e (gM i) + paternalMean e (gP i)))

/-- For a finite sample with four shared linear parental-age parameters, independent parental
`phasingLaw` pairs give an observation likelihood equal to the phasing factor times the mutation
factor. The phased maternal, phased paternal and combined unphased counts have the joint product
law of Poisson variables of means `p λM`, `p λP` and `(1-p)(λM+λP)`, respectively.

For a positive observed total, the phasing factor has the unique maximizer
`(yM+yP)/(yM+yP+yU)`; it also maximizes the individual full likelihood, uniquely when its mutation
factor is positive. At total zero every phasing probability maximizes. Provided the fixed phasing
factors are positive, on the positive-rate domain the product objective has logarithm equal to the
reduced log-likelihood plus a constant independent of all four mutation parameters, and the two
have the same maximizers there. No independence across probands is needed to define this product
objective; the observation-mass conclusion is for each proband separately.

The mass and joint-law clauses include zero rates and endpoint phasing probabilities. Evaluated
means, rather than intercepts, are constrained to be nonnegative. Strict positivity in the log
clause avoids assigning statistical meaning to Lean's totalized `Real.log 0`. Measurability and a
finite index type make the probabilistic laws and the sample objective explicit.

Source: Z. Gao et al., "Overlooked roles of DNA damage and maternal age in generating human
germline mutations", Proc. Natl. Acad. Sci. USA 116 (2019),
https://doi.org/10.1073/pnas.1901259116, Materials and Methods,
"Estimation of Sex-Specific Mutation Parameters with a Model-Based Approach".
The source states that the two factors can be maximized separately; the explicit maximizer
`(yM+yP)/(yM+yP+yU)`, its uniqueness and the zero-total case, and the three-way independent-Poisson
restatement are derived here from the stated model. -/
public theorem_wanted parental_age_likelihood_factorization {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : ParentalAgeEffects) (gM gP : Fin n → ℝ) (lamM lamP : Fin n → ℝ≥0)
    (p : Fin n → I) (XM YM XP YP YU : Fin n → Ω → ℕ)
    (hMrate : ∀ i, (lamM i : ℝ) = maternalMean e (gM i))
    (hPrate : ∀ i, (lamP i : ℝ) = paternalMean e (gP i))
    (hMlaw : ∀ i, HasLaw (fun ω => (XM i ω, YM i ω)) (phasingLaw (lamM i) (p i)) μ)
    (hPlaw : ∀ i, HasLaw (fun ω => (XP i ω, YP i ω)) (phasingLaw (lamP i) (p i)) μ)
    (hPM : ∀ i, IndepFun (fun ω => (XM i ω, YM i ω)) (fun ω => (XP i ω, YP i ω)) μ)
    (hXM : ∀ i, Measurable (XM i)) (hYM : ∀ i, Measurable (YM i))
    (hXP : ∀ i, Measurable (XP i)) (hYP : ∀ i, Measurable (YP i))
    (hU : ∀ i ω, YU i ω = (XM i ω - YM i ω) + (XP i ω - YP i ω))
    (yM yP yU : Fin n → ℕ) :
    (∀ i, μ.real {ω | YM i ω = yM i ∧ YP i ω = yP i ∧ YU i ω = yU i} =
      phasingFactor (p i) (yM i) (yP i) (yU i) *
        mutationFactor (lamM i) (lamP i) (yM i) (yP i) (yU i)) ∧
    (∀ i, HasLaw (fun ω => (YM i ω, YP i ω, YU i ω))
      ((poissonMeasure (unitInterval.toNNReal (p i) * lamM i)).prod
        ((poissonMeasure (unitInterval.toNNReal (p i) * lamP i)).prod
          (poissonMeasure
            (unitInterval.toNNReal (unitInterval.symm (p i)) * (lamM i + lamP i))))) μ) ∧
    (∀ i, 0 < yM i + yP i + yU i →
      ∃ pHat : I, (pHat : ℝ) = ((yM i + yP i : ℕ) : ℝ) /
          ((yM i + yP i + yU i : ℕ) : ℝ) ∧
        IsMaxOn (fun q => phasingFactor q (yM i) (yP i) (yU i)) Set.univ pHat ∧
        (∀ q : I, IsMaxOn (fun r => phasingFactor r (yM i) (yP i) (yU i)) Set.univ q ↔
          q = pHat) ∧
        IsMaxOn (fun q => phasingFactor q (yM i) (yP i) (yU i) *
          mutationFactor (lamM i) (lamP i) (yM i) (yP i) (yU i)) Set.univ pHat ∧
        (0 < mutationFactor (lamM i) (lamP i) (yM i) (yP i) (yU i) →
          ∀ q : I, IsMaxOn (fun r => phasingFactor r (yM i) (yP i) (yU i) *
            mutationFactor (lamM i) (lamP i) (yM i) (yP i) (yU i)) Set.univ q ↔
              q = pHat)) ∧
    (∀ i, yM i + yP i + yU i = 0 → ∀ q : I,
      IsMaxOn (fun r => phasingFactor r (yM i) (yP i) (yU i) *
        mutationFactor (lamM i) (lamP i) (yM i) (yP i) (yU i)) Set.univ q) ∧
    ((∀ i, 0 < phasingFactor (p i) (yM i) (yP i) (yU i)) →
      ∃ C : ℝ, ∀ b : ParentalAgeEffects, PositiveRates b gM gP →
        Real.log (likelihood b gM gP p yM yP yU) =
          C + reducedLogLikelihood b gM gP yM yP yU ∧
        (IsMaxOn (fun b' => likelihood b' gM gP p yM yP yU)
            {b' | PositiveRates b' gM gP} b ↔
          IsMaxOn (fun b' => reducedLogLikelihood b' gM gP yM yP yU)
            {b' | PositiveRates b' gM gP} b))

end WantedExt.Biology.ParentalAgeLikelihoodWanted
