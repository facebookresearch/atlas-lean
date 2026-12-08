/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Order.Interval.Set.ProjIcc
public import MathlibExt.Probability.Distributions.Dirichlet

@[expose] public section

namespace WantedExt.Biology.BinomialMixtureGenotypeWanted

open MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal

/-- **Genotypes at a position.** Homozygous reference, heterozygous, and homozygous non-reference,
respectively. -/
abbrev Genotype := Fin 3

def aa : Genotype := 0

def ab : Genotype := 1

def bb : Genotype := 2

structure Parameters where
  pi : Genotype → ℝ
  mu : Genotype → unitInterval

def Admissible (p : Parameters) : Prop :=
  (∀ k, 0 < p.pi k) ∧ (∑ k, p.pi k) = 1

noncomputable def readMass (N a : ℕ) (mu : unitInterval) : ℝ :=
  (binomial N mu).real {a}

noncomputable def evidence (p : Parameters) (N a : ℕ) : ℝ :=
  ∑ k, p.pi k * readMass N a (p.mu k)

noncomputable def posterior (p : Parameters) (N a : ℕ) (k : Genotype) : ℝ :=
  p.pi k * readMass N a (p.mu k) / evidence p N a

noncomputable def updatePi {T : ℕ} (G : Fin T → Genotype)
    (delta : Genotype → ℝ) (k : Genotype) : ℝ :=
  ((∑ i, if G i = k then (1 : ℝ) else 0) + delta k) /
    ∑ j, ((∑ i, if G i = j then (1 : ℝ) else 0) + delta j)

noncomputable def muDenominator {T : ℕ} (N : Fin T → ℕ) (G : Fin T → Genotype)
    (alpha beta : Genotype → ℝ) (k : Genotype) : ℝ :=
  (∑ i, if G i = k then (N i : ℝ) else 0) + alpha k + beta k - 2

noncomputable def updateMu {T : ℕ} (N a : Fin T → ℕ) (G : Fin T → Genotype)
    (alpha beta : Genotype → ℝ) (k : Genotype) : ℝ :=
  ((∑ i, if G i = k then (a i : ℝ) else 0) + alpha k - 1) /
    muDenominator N G alpha beta k

/-- **Complete-data posterior kernel.** The complete-data posterior kernel, omitting positive
parameter-independent normalizers. The Beta factors use their continuous endpoint values for
shapes at least one: `0 ^ 0 = 1`. They do not use the open-support representative of the Beta
density at its endpoints. -/
noncomputable def posteriorKernel {T : ℕ} (N a : Fin T → ℕ)
    (delta alpha beta : Genotype → ℝ) (p : Parameters) (G : Fin T → Genotype) : ℝ≥0∞ :=
  (∏ i, ENNReal.ofReal (p.pi (G i)) * binomial (N i) (p.mu (G i)) {a i}) *
    ∏ k, ENNReal.ofReal (p.pi k) ^ (delta k - 1) *
      ENNReal.ofReal (p.mu k : ℝ) ^ (alpha k - 1) *
      ENNReal.ofReal (1 - (p.mu k : ℝ)) ^ (beta k - 1)

/-- **Complete-data log posterior.** The extended-real logarithm of the complete-data posterior
kernel; it is `−∞` where the kernel vanishes. -/
noncomputable def logPosterior {T : ℕ} (N a : Fin T → ℕ)
    (delta alpha beta : Genotype → ℝ) (p : Parameters) (G : Fin T → Genotype) : EReal :=
  ENNReal.log (posteriorKernel N a delta alpha beta p G)

/-- **Hard genotype assignment.** Each position gets a genotype of largest posterior under the
parameters, with ties broken in the order `aa`, `ab`, `bb`. -/
noncomputable def hardAssignment {T : ℕ} (p : Parameters) (N a : Fin T → ℕ) :
    Fin T → Genotype := by
  classical
  exact fun i =>
    if posterior p (N i) (a i) ab ≤ posterior p (N i) (a i) aa ∧
        posterior p (N i) (a i) bb ≤ posterior p (N i) (a i) aa then aa
    else if posterior p (N i) (a i) bb ≤ posterior p (N i) (a i) ab then ab else bb

noncomputable def priorMeans (delta alpha beta : Genotype → ℝ) : Parameters where
  pi k := delta k / ∑ j, delta j
  mu k := Set.projIcc 0 1 zero_le_one (alpha k / (alpha k + beta k))

/-- **Updated parameters.** The weights `updatePi` and the read probabilities `updateMu`, projected
onto `[0, 1]`; the projection is the identity for valid counts, shapes at least one and a
positive denominator. -/
noncomputable def updatedParameters {T : ℕ} (N a : Fin T → ℕ) (G : Fin T → Genotype)
    (delta alpha beta : Genotype → ℝ) : Parameters where
  pi k := updatePi G delta k
  mu k := Set.projIcc 0 1 zero_le_one (updateMu N a G alpha beta k)

structure FitState (T : ℕ) where
  parameters : Parameters
  assignment : Fin T → Genotype
  running : Bool

noncomputable def advance {T : ℕ} (N a : Fin T → ℕ)
    (delta alpha beta : Genotype → ℝ) (s : FitState T) : FitState T := by
  classical
  exact if s.running then
    let G := hardAssignment s.parameters N a
    let p := updatedParameters N a G delta alpha beta
    ⟨p, G, decide (logPosterior N a delta alpha beta s.parameters s.assignment <
      logPosterior N a delta alpha beta p G)⟩
  else s

/-- **The fitting sequence.** Step `0` takes the prior means and the hard assignment under them.
Each later step, while running, reassigns genotypes, updates the parameters, and keeps running
exactly when the complete-data log posterior increased. -/
noncomputable def fit {T : ℕ} (N a : Fin T → ℕ) (delta alpha beta : Genotype → ℝ) :
    ℕ → FitState T
  | 0 => let p := priorMeans delta alpha beta
    ⟨p, hardAssignment p N a, true⟩
  | t + 1 => advance N a delta alpha beta (fit N a delta alpha beta t)

/-- **Admissible updates.** Every `μ` update attempted while the fit is running has a positive
denominator. -/
def AdmissibleUpdates {T : ℕ} (N a : Fin T → ℕ) (delta alpha beta : Genotype → ℝ) : Prop :=
  ∀ t, (fit N a delta alpha beta t).running = true → ∀ k,
    0 < muDenominator N
      (hardAssignment (fit N a delta alpha beta t).parameters N a) alpha beta k

structure Specification (T : ℕ) (N a : Fin T → ℕ) (delta alpha beta : Genotype → ℝ) where
  jointLaw : Parameters → ℕ → Measure (Genotype × ℕ)
  jointLaw_eq : ∀ p n, jointLaw p n =
    ∑ k, ENNReal.ofReal (p.pi k) • (binomial n (p.mu k)).map (fun r => (k, r))
  joint_probability : ∀ p, Admissible p → ∀ n, IsProbabilityMeasure (jointLaw p n)
  genotypePrior_eq : ∀ p, Admissible p → ∀ n k,
    (jointLaw p n).real {x | x.1 = k} = p.pi k
  conditionalLaw_eq : ∀ p, Admissible p → ∀ n k,
    (ProbabilityTheory.cond (jointLaw p n) {x | x.1 = k}).map Prod.snd = binomial n (p.mu k)
  posterior_eq : ∀ p, Admissible p → ∀ n r, 0 < evidence p n r → ∀ k,
    (ProbabilityTheory.cond (jointLaw p n) {x | x.2 = r}).real {x | x.1 = k} =
      posterior p n r k
  piPrior : Measure (Genotype → ℝ)
  piPrior_eq : piPrior = dirichletMeasure delta
  piPrior_probability : IsProbabilityMeasure piPrior
  muPrior : Genotype → Measure ℝ
  muPrior_eq : ∀ k, muPrior k = betaMeasure (alpha k) (beta k)
  muPrior_probability : ∀ k, IsProbabilityMeasure (muPrior k)
  initial_pi : ∀ k, (fit N a delta alpha beta 0).parameters.pi k = delta k / ∑ j, delta j
  initial_mu : ∀ k, ((fit N a delta alpha beta 0).parameters.mu k : ℝ) =
    alpha k / (alpha k + beta k)
  admissible : ∀ t, Admissible (fit N a delta alpha beta t).parameters
  evidence_positive : ∀ t i, 0 < evidence (fit N a delta alpha beta t).parameters (N i) (a i)
  running_initial : (fit N a delta alpha beta 0).running = true
  initial_assignment : ∀ i k,
    posterior (fit N a delta alpha beta 0).parameters (N i) (a i) k ≤
      posterior (fit N a delta alpha beta 0).parameters (N i) (a i)
        ((fit N a delta alpha beta 0).assignment i)
  assignment : ∀ t, (fit N a delta alpha beta t).running = true → ∀ i k,
    posterior (fit N a delta alpha beta t).parameters (N i) (a i) k ≤
      posterior (fit N a delta alpha beta t).parameters (N i) (a i)
        ((fit N a delta alpha beta (t + 1)).assignment i)
  pi_update : ∀ t, (fit N a delta alpha beta t).running = true → ∀ k,
    (fit N a delta alpha beta (t + 1)).parameters.pi k =
      updatePi (fit N a delta alpha beta (t + 1)).assignment delta k
  mu_update : ∀ t, (fit N a delta alpha beta t).running = true → ∀ k,
    ((fit N a delta alpha beta (t + 1)).parameters.mu k : ℝ) =
      updateMu N a (fit N a delta alpha beta (t + 1)).assignment alpha beta k
  running_next : ∀ t, (fit N a delta alpha beta (t + 1)).running = true ↔
    (fit N a delta alpha beta t).running = true ∧
      logPosterior N a delta alpha beta (fit N a delta alpha beta t).parameters
          (fit N a delta alpha beta t).assignment <
        logPosterior N a delta alpha beta (fit N a delta alpha beta (t + 1)).parameters
          (fit N a delta alpha beta (t + 1)).assignment
  halted : ∀ t, (fit N a delta alpha beta t).running = false →
    fit N a delta alpha beta (t + 1) = fit N a delta alpha beta t
  variant : Parameters → ℕ → ℕ → ℝ → Prop
  variant_eq : ∀ p n r threshold, variant p n r threshold ↔
    threshold ≤ posterior p n r ab + posterior p n r bb

/-- SNVMix1's three-genotype binomial mixture and hard-assignment parameter-fitting model
over `T` training positions, with the genotype posterior interpreted as conditional probability
under the generative joint law. The priors are `Dirichlet(delta)` and `Beta(alpha k, beta k)`.
Read probabilities are free parameters in the closed interval `[0,1]`, expected near
`1`, `1/2`, and `0` for `aa`, `ab`, and `bb`. The variant cutoff is an explicit argument.

Parameters start at the prior means, with the initial assignment chosen by an E-step.
Each running step chooses posterior maximizers and applies the displayed indicator updates.
The first non-increasing extended-real complete-data log posterior stops further iteration;
there is no finite-termination assertion. Zero posterior density has logarithm `−∞`.
Beta kernel endpoint values are taken by continuity, including exponent zero.

Valid counts, positive Dirichlet shapes, Beta shapes at least one, and positive denominators
along the attempted updates are the well-definedness conditions. In particular, no interior
restriction is imposed on the iterates or updates. The source's shapes
`alpha = (1000, 500, 1)` and `beta = (1, 500, 1000)` allow empty-class updates of `1` and `0`.
The auxiliary projections in `priorMeans` and `updatedParameters` are identities under these
conditions, as specified by `initial_mu` and `mu_update`.

The mixture-weight update follows the source's equation (3), with `+ delta`. With the standard
`Dirichlet(delta)` shape convention, the MAP mode instead uses `delta - 1`; the displayed
rule corresponds to shapes `delta + 1`. Thus this interface records the fitting rule without
asserting posterior maximization or improvement at every update. It uses hard indicators,
not the responsibilities of soft EM.

Source: R. Goya et al., "SNVMix: predicting single nucleotide variants from next-generation
sequencing of tumors", Bioinformatics 26(6) (2010), 730–736, Methods, equations (1)–(8),
https://doi.org/10.1093/bioinformatics/btq040. -/
public def_wanted snvmix1 (T : ℕ) (N a : Fin T → ℕ) (delta alpha beta : Genotype → ℝ)
    (hcounts : ∀ i, a i ≤ N i) (hdelta : ∀ k, 0 < delta k)
    (halpha : ∀ k, 1 ≤ alpha k) (hbeta : ∀ k, 1 ≤ beta k)
    (hupdates : AdmissibleUpdates N a delta alpha beta) :
    Specification T N a delta alpha beta

end WantedExt.Biology.BinomialMixtureGenotypeWanted
