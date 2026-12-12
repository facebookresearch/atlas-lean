/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.ConditionalProbability
public import Domains.Biology.CancerGenomics.SNVMixHardFit

@[expose] public section

namespace WantedExt.Biology.BinomialMixtureGenotypeWanted

open MeasureTheory ProbabilityTheory Domains.Biology.CancerGenomics.SNVMix
open scoped unitInterval ENNReal

/-- **Admissible updates.** Every `μ` update attempted while the fit is running has a positive
denominator. -/
def AdmissibleUpdates {T : ℕ} (p : Prior) (x : Fin T → Site) (ha : ∀ k, 1 ≤ p.alpha k)
    (hb : ∀ k, 1 ≤ p.beta k) : Prop :=
  ∀ t, (hardFit p x ha hb t).running = true → ∀ k,
    0 < (∑ i, (indicators (hardAssignment (hardFit p x ha hb t).parameters x) i).weights k *
      (x i).depth) + p.alpha k + p.beta k - 2

structure Specification {T : ℕ} (p : Prior) (x : Fin T → Site) (ha : ∀ k, 1 ≤ p.alpha k)
    (hb : ∀ k, 1 ≤ p.beta k) where
  jointLaw : Parameters → ℕ → Measure (Fin 3 × ℕ)
  jointLaw_eq : ∀ θ n, jointLaw θ n =
    ∑ k, ENNReal.ofReal (θ.mix.weights k) • (binomial n (θ.mu k)).map (fun r => (k, r))
  joint_probability : ∀ θ n, IsProbabilityMeasure (jointLaw θ n)
  genotypePrior_eq : ∀ θ n k, (jointLaw θ n).real {y | y.1 = k} = θ.mix.weights k
  conditionalLaw_eq : ∀ θ n k, 0 < θ.mix.weights k →
    (ProbabilityTheory.cond (jointLaw θ n) {y | y.1 = k}).map Prod.snd = binomial n (θ.mu k)
  posterior_eq : ∀ θ (s : Site) (h : 0 < evidence θ s) k,
    (ProbabilityTheory.cond (jointLaw θ s.depth) {y | y.2 = (s.refCount : ℕ)}).real
        {y | y.1 = k} = (posterior θ s h).weights k
  piPrior : Measure (Fin 3 → ℝ)
  piPrior_eq : piPrior = dirichletMeasure p.delta
  piPrior_probability : IsProbabilityMeasure piPrior
  muPrior : Fin 3 → Measure ℝ
  muPrior_eq : ∀ k, muPrior k = betaMeasure (p.alpha k) (p.beta k)
  muPrior_probability : ∀ k, IsProbabilityMeasure (muPrior k)
  initial_mix : ∀ k, (hardFit p x ha hb 0).parameters.mix.weights k = p.delta k / ∑ j, p.delta j
  initial_mu : ∀ k, ((hardFit p x ha hb 0).parameters.mu k : ℝ) =
    p.alpha k / (p.alpha k + p.beta k)
  evidence_positive : ∀ t i, 0 < evidence (hardFit p x ha hb t).parameters (x i)
  running_initial : (hardFit p x ha hb 0).running = true
  initial_assignment : IsMAPAssignment (hardFit p x ha hb 0).parameters x (evidence_positive 0)
    (hardFit p x ha hb 0).assignment
  assignment : ∀ t, (hardFit p x ha hb t).running = true →
    IsMAPAssignment (hardFit p x ha hb t).parameters x (evidence_positive t)
      (hardFit p x ha hb (t + 1)).assignment
  mix_update : ∀ t, (hardFit p x ha hb t).running = true →
    (hardFit p x ha hb (t + 1)).parameters.mix = paperMix p (hardFit p x ha hb (t + 1)).assignment
  mu_update : ∀ t, (hardFit p x ha hb t).running = true → ∀ k,
    ((hardFit p x ha hb (t + 1)).parameters.mu k : ℝ) =
      ((counts x (indicators (hardFit p x ha hb (t + 1)).assignment) k).successes +
          p.alpha k - 1) /
        ((∑ i, (indicators (hardFit p x ha hb (t + 1)).assignment i).weights k * (x i).depth) +
          p.alpha k + p.beta k - 2)
  running_next : ∀ t, (hardFit p x ha hb (t + 1)).running = true ↔
    (hardFit p x ha hb t).running = true ∧
      completeScore p x (hardFit p x ha hb t).assignment (hardFit p x ha hb t).parameters <
        completeScore p x (hardFit p x ha hb (t + 1)).assignment
          (hardFit p x ha hb (t + 1)).parameters
  halted : ∀ t, (hardFit p x ha hb t).running = false →
    hardFit p x ha hb (t + 1) = hardFit p x ha hb t
  variant : ∀ (θ : Parameters) (s : Site), 0 < evidence θ s → ℝ → Prop
  variant_eq : ∀ θ s h threshold, variant θ s h threshold ↔ threshold ≤ variantProbability θ s h

/-- SNVMix1's three-class binomial mixture and hard-assignment parameter fitting over `T`
training sites, on the model of `Domains.Biology.CancerGenomics.SNVMix`, with the class
posterior interpreted as conditional probability under the generative joint law. The priors are
`Dirichlet(p.delta)` and `Beta(p.alpha k, p.beta k)`. Read probabilities are free parameters in
the closed interval `[0,1]`, expected near `1`, `1/2`, and `0` for the classes `0`, `1` and `2`
(`aa`, `ab` and `bb`). The variant cutoff is an explicit argument.

The fit is `hardFit`. Parameters start at the prior means `initial p`, with the initial
assignment chosen by `hardAssignment`, whose ties go to the earlier class. Each running step
chooses posterior maximizers and applies the indicator updates `assignedUpdate`. The first
step at which the complete-data score `completeScore` does not strictly increase stops further
iteration; there is no finite-termination assertion. Beta kernel endpoint values are taken by
continuity, including exponent zero.

Beta shapes at least one and positive denominators along the attempted updates are the
well-definedness conditions; counts at most the depth and positive Dirichlet shapes are part of
`Site` and `Prior`. In particular, no interior restriction is imposed on the iterates or
updates. The source's shapes `alpha = (1000, 500, 1)` and `beta = (1, 500, 1000)` allow
empty-class updates of `1` and `0`.

The mixture-weight update is `paperMix`, the source's equation (3), with `+ delta`. With the
standard `Dirichlet(delta)` shape convention, the MAP mode instead uses `delta - 1`; the
displayed rule corresponds to shapes `delta + 1`. Thus this interface records the fitting rule
without asserting posterior maximization or improvement at every update. It uses hard
indicators, not the responsibilities of soft EM.

Source: R. Goya et al., "SNVMix: predicting single nucleotide variants from next-generation
sequencing of tumors", Bioinformatics 26(6) (2010), 730–736, Methods, equations (1)–(8),
https://doi.org/10.1093/bioinformatics/btq040. -/
public def_wanted snvmix1 {T : ℕ} (p : Prior) (x : Fin T → Site)
    (ha : ∀ k, 1 ≤ p.alpha k) (hb : ∀ k, 1 ≤ p.beta k)
    (hupdates : AdmissibleUpdates p x ha hb) :
    Specification p x ha hb

end WantedExt.Biology.BinomialMixtureGenotypeWanted
