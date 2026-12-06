/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.Kinship
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Posterior survival and hazard of a possible carrier -/

@[expose] public section

namespace WantedExt.Biology.PosteriorSurvivalHazardWanted

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Biology.StatisticalGenetics.Kinship
open scoped ENNReal NNReal

/-- Ordered paternal and maternal disease-allele indicators; `00` is non-carrier. -/
abbrev Genotype := Fin 2 → Bool

/-- Mendelian transmission chooses each parental allele independently with probability `1/2`. -/
noncomputable def transmission (father mother child : Genotype) : ℝ≥0∞ :=
  ∑ a : Fin 2, ∑ b : Fin 2,
    if child = (fun k => if k = 0 then father a else mother b) then 1 / 4 else 0

/-- Founder prior or parental transmission factor in the pedigree genotype distribution. -/
noncomputable def genotypeFactor {n : ℕ} (P : Pedigree n)
    (founder : Fin n → PMF Genotype) (x : Fin n → Genotype) (j : Fin n) : ℝ≥0∞ :=
  match P.parents j with
  | none => founder j (x j)
  | some parents => transmission (x (parents 0)) (x (parents 1)) (x j)

/-- An unobserved phenotype, right censoring, or an exact diagnosis age. -/
inductive OnsetObservation where
  | unobserved
  | diseaseFree (age : ℝ≥0)
  | diagnosed (age : ℝ≥0)

/-- Known genotypes and relatives' onset observations. The individual's disease-free age is
    supplied separately. -/
structure FamilyHistory (n : ℕ) (i : Fin n) where
  genotypes : Fin n → Option Genotype
  onsets : {j : Fin n // j ≠ i} → OnsetObservation

/-- Likelihood of an observed genotype, or no genotype information. -/
noncomputable def genotypeEvidence (known : Option Genotype) (g : Genotype) : ℝ≥0∞ :=
  match known with
  | none => 1
  | some observed => if g = observed then 1 else 0

/-- Phenotype likelihood: survival for censoring and density for an exact diagnosis. -/
noncomputable def onsetEvidence (ν : ProbabilityMeasure ℝ≥0∞) (density : ℝ → ℝ≥0∞) :
    OnsetObservation → ℝ≥0∞
  | .unobserved => 1
  | .diseaseFree age => ν (Ioi (age : ℝ≥0∞))
  | .diagnosed age => density (age : ℝ)

/-- Unnormalized Bayes law of the individual's genotype and onset, obtained from the pedigree
    prior and the independent genotype-specific observation likelihoods. Infinite onset age
    allows an individual never to develop the disease. -/
noncomputable def historyLaw {n : ℕ} (i : Fin n) (q : PMF (Fin n → Genotype))
    (onset : Fin n → Genotype → ProbabilityMeasure ℝ≥0∞)
    (density : Fin n → Genotype → ℝ → ℝ≥0∞) (H : FamilyHistory n i) :
    Measure (Genotype × ℝ≥0∞) :=
  ∑ x : Fin n → Genotype,
    (q x * (∏ j, genotypeEvidence (H.genotypes j) (x j)) *
      ∏ j : {j : Fin n // j ≠ i}, onsetEvidence (onset j.1 (x j.1))
        (density j.1 (x j.1)) (H.onsets j)) •
      (Measure.dirac (x i)).prod (onset i (x i) : Measure ℝ≥0∞)

/-- Being disease-free at a finite age. -/
def unaffected (t : ℝ) : Set (Genotype × ℝ≥0∞) :=
  {z | ENNReal.ofReal t < z.2}

/-- Survival is the tail probability of an onset law. -/
noncomputable def survival (ν : Measure ℝ≥0∞) (t : ℝ) : ℝ :=
  ν.real (Ioi (ENNReal.ofReal t))

/-- Carrier probability under a joint genotype/onset law. -/
noncomputable def carrierProbability (ν : Measure (Genotype × ℝ≥0∞)) : ℝ :=
  ν.real {z | z.1 ≠ (fun _ => false)}

/-- A nonnegative hazard whose survival-weighted density accounts for the loss of survival
    from age `τ`. This integral formulation allows piecewise hazards. -/
def HasHazardFrom (S hazard : ℝ → ℝ) (τ : ℝ) : Prop :=
  (∀ t ≥ τ, 0 ≤ hazard t) ∧
    ∀ t ≥ τ, IntervalIntegrable (fun u => S u * hazard u) volume τ t ∧
      S τ - S t = ∫ u in τ..t, S u * hazard u

/-- Posterior survival and hazard of a possible carrier in a finite Mendelian pedigree.
    Independent founder genotypes and Mendelian transmission give the genotype prior.
    Onset ages are conditionally independent given genotypes, with each onset law depending
    only on its own genotype. All carrier genotypes of the individual share one onset law.

    Family-history likelihoods use density values for exact diagnosis ages and survival
    probabilities for right censoring, as in the source. For a diagnosed relative, `hdensity`
    identifies the specified measurable density with the finite part of the onset law; a mass
    at infinite onset is permitted. Thus exact histories need not have positive event
    probability. `hH` requires finite positive likelihood including survival to `τ`, and the two
    component survivals at `τ` are positive so that the conditional ratios are defined.
    The conclusion holds for each such history and every age after `τ`.

    Hazards are characterized by their survival-weighted densities. Division at zero posterior
    survival gives the zero extension beyond the at-risk domain. The posterior hazard uses
    the updated carrier probability as its mixture weight. This weight is nonincreasing
    when the carrier hazard dominates the non-carrier hazard; without that relative-risk
    condition an unconditional monotonicity claim is not valid. Forward–backward pedigree
    recursions are the separate inference result used to compute the genotype posterior.

    Source: G. Nuel, A. Lefebvre and O. Bouaziz, "Computing individual risks based on family
    history in genetic disease in the presence of competing risks", Computational and
    Mathematical Methods in Medicine 2017 (2017), 9193630, Section 2.1, Equation (1),
    Section 2.2, Theorem 1, and Section 2.3, Theorem 2, Equations (9)–(10),
    https://doi.org/10.1155/2017/9193630. -/
public theorem_wanted posterior_survival_hazard
    {n : ℕ} (P : Pedigree n) (i : Fin n) (founder : Fin n → PMF Genotype)
    (q : PMF (Fin n → Genotype))
    (hgenotype : ∀ x, q x = ∏ j, genotypeFactor P founder x j)
    (onset : Fin n → Genotype → ProbabilityMeasure ℝ≥0∞)
    (density : Fin n → Genotype → ℝ → ℝ≥0∞) (H : FamilyHistory n i)
    (hdensity : ∀ j : {j : Fin n // j ≠ i}, ∀ age,
      H.onsets j = .diagnosed age → ∀ g,
        Measurable (density j.1 g) ∧
        ((onset j.1 g : Measure ℝ≥0∞).restrict {a | a ≠ ∞}).map ENNReal.toReal =
          volume.withDensity (density j.1 g))
    (ν₀ ν₁ : ProbabilityMeasure ℝ≥0∞)
    (hcarrier : ∀ g, onset i g = if g = (fun _ => false) then ν₀ else ν₁)
    (τ : ℝ) (hτ : 0 ≤ τ) (hazard₀ hazard₁ : ℝ → ℝ)
    (hS₀ : 0 < survival ν₀ τ) (hS₁ : 0 < survival ν₁ τ)
    (hhazard₀ : HasHazardFrom (survival ν₀) hazard₀ τ)
    (hhazard₁ : HasHazardFrom (survival ν₁) hazard₁ τ)
    (hH : 0 < (historyLaw i q onset density H).real (unaffected τ)) :
    let Q := cond (historyLaw i q onset density H) (unaffected τ)
    let π := carrierProbability Q
    let S := survival (Q.map Prod.snd)
    let S₀ := survival ν₀
    let S₁ := survival ν₁
    let w := fun t => carrierProbability (cond Q (unaffected t))
    π ∈ Icc 0 1 ∧
    (∀ t ≥ τ, S t = π * (S₁ t / S₁ τ) + (1 - π) * (S₀ t / S₀ τ)) ∧
    ∃ hazard : ℝ → ℝ, HasHazardFrom S hazard τ ∧
      (∀ t ≥ τ, hazard t = (1 / S t) *
        (π * (S₁ t / S₁ τ) * hazard₁ t + (1 - π) * (S₀ t / S₀ τ) * hazard₀ t)) ∧
      (∀ t ≥ τ, 0 < S t → w t = π * (S₁ t / S₁ τ) / S t) ∧
      (∀ t ≥ τ, 0 < S t → hazard t = w t * hazard₁ t + (1 - w t) * hazard₀ t) ∧
      ((∀ t ≥ τ, hazard₀ t ≤ hazard₁ t) → AntitoneOn w {t | τ ≤ t ∧ 0 < S t})

end WantedExt.Biology.PosteriorSurvivalHazardWanted
