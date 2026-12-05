/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Categorical likelihood for complexity of infection and allele frequencies -/

@[expose] public section

namespace WantedExt.Biology.CategoricalLikelihoodWanted

open MeasureTheory ProbabilityTheory

/-- Calls `0`, `1`, `2` encode homozygous minor, heterozygous, homozygous major,
respectively; their numerical genotype codes are `0`, `0.5`, `1`. -/
abbrev Call := Fin 3

/-- The true call determined by the number `a` of major alleles among `m` lineages. -/
def callOfCount (m a : ℕ) : Call :=
  if a = 0 then 0 else if a = m then 2 else 1

/-- True-call distribution from `m` independent lineages with common major-allele frequency `p`.
The binomial distribution counts major alleles before collapsing to the three calls. -/
noncomputable def trueCallLaw (m : ℕ) (p : unitInterval) : PMF Call :=
  ((binomial m p).map (callOfCount m)).toPMF

/-- The three categorical probabilities for a positive complexity of infection. -/
noncomputable def trueCallMass (m : ℕ) (p : ℝ) (b : Call) : ℝ :=
  if b = 2 then p ^ m else if b = 0 then (1 - p) ^ m
  else 1 - p ^ m - (1 - p) ^ m

/-- Conditional observation errors: `E b o` is the probability of observed call `o` given
true call `b`. Homozygous calls become heterozygous with probability `e₁`; heterozygous
calls become homozygous with total probability `e₂`. The split between the two homozygous
outcomes is left to `E`; each row is normalized because it is a PMF. -/
def IsErrorMatrix (E : Call → PMF Call) (e₁ e₂ : unitInterval) : Prop :=
  (E 0 0).toReal = 1 - (e₁ : ℝ) ∧ (E 0 1).toReal = (e₁ : ℝ) ∧ E 0 2 = 0 ∧
  (E 2 2).toReal = 1 - (e₁ : ℝ) ∧ (E 2 1).toReal = (e₁ : ℝ) ∧ E 2 0 = 0 ∧
  (E 1 1).toReal = 1 - (e₂ : ℝ) ∧
  (E 1 0).toReal + (E 1 2).toReal = (e₂ : ℝ)

/-- Independent observed calls across hosts and loci, with independent conditional errors.
The same locus frequency and error matrix are used for every host in the homogeneous population. -/
noncomputable def observedLaw (n k : ℕ) (M : Fin n → ℕ)
    (P : Fin k → unitInterval) (E : Call → PMF Call) :
    Measure (Fin n → Fin k → Call) :=
  Measure.pi fun i => Measure.pi fun j => ((trueCallLaw (M i) (P j)).bind E).toMeasure

/-- Likelihood after marginalizing each latent true call inside its host–locus factor. -/
noncomputable def likelihood (n k : ℕ) (M : Fin n → ℕ) (P : Fin k → unitInterval)
    (E : Call → PMF Call) (B : Fin n → Fin k → Call) : ℝ :=
  ∏ i, ∏ j, ∑ b : Call, (E b (B i j)).toReal * trueCallMass (M i) (P j) b

/-- For finitely many hosts and biallelic loci, positive integer complexities of infection
and major-allele frequencies strictly between zero and one, independent lineages drawn from
one homogeneous population give true-call probabilities `p ^ m`, `(1 - p) ^ m`, and
`1 - p ^ m - (1 - p) ^ m` for major homozygotes, minor homozygotes, and heterozygotes.
With conditional error probabilities `e₁`, `e₂` and independent observation errors, the
observed-data probability is the product over hosts and loci of the sum over the three true
calls of conditional observation probability times true-call probability.

The likelihood formula applies to every normalized error matrix satisfying `IsErrorMatrix`;
it does not require a particular split of heterozygote-to-homozygote errors. The source uses
this likelihood for joint Metropolis–Hastings inference of `M`, `P`, and optionally `e₁`, `e₂`
under uniform priors. This inference procedure is context: no convergence or exact finite-run
sampling assertion, or uniform probability distribution on all positive integers, is claimed.

Source: H.-H. Chang et al., "THE REAL McCOIL: A method for the concurrent estimation of the
complexity of infection and SNP allele frequency for malaria parasites", PLoS Computational
Biology 13 (2017), e1005348, Materials and Methods, "Categorical method", Equations 1–2
and Table 1, https://doi.org/10.1371/journal.pcbi.1005348. -/
public theorem_wanted categorical_likelihood (n k : ℕ) (M : Fin n → ℕ)
    (P : Fin k → unitInterval) (hM : ∀ i, 1 ≤ M i)
    (hP : ∀ j, 0 < (P j : ℝ) ∧ (P j : ℝ) < 1)
    (e₁ e₂ : unitInterval) (E : Call → PMF Call) (hE : IsErrorMatrix E e₁ e₂)
    (B : Fin n → Fin k → Call) :
    (∀ i j b, (trueCallLaw (M i) (P j) b).toReal = trueCallMass (M i) (P j) b) ∧
    IsProbabilityMeasure (observedLaw n k M P E) ∧
    (observedLaw n k M P E).real {B} = likelihood n k M P E B

end WantedExt.Biology.CategoricalLikelihoodWanted
