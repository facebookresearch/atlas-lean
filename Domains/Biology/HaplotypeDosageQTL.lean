/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Haplotype-dosage QTL model identities

This module defines the finite inheritance posteriors, dosage regressions, posterior
relationships, Gaussian fits, and stratified permutation scan for a diallel.

## Main definitions

* `WantedExt.Biology.HaplotypeDosageQTLWanted.Haplotype`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.Genotype`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.Diplotype`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.Diallel`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.Hap`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.Geno`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.Dip`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.Observation`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.InheritancePosterior`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.genotypeLaw`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.uniformFiniteLaw`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.homologAt`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.HomologPair`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.homologLabelLaw`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.diplotypeLabelLaw`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.independentLabelDraws`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.labelEqualityProbability`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.haplotypeMultiplicity`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.diplotypeMultiplicity`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.haplotypeDosage`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.diplotypeDosage`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.epistasisDosage`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.relationship`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.matchingProbability`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.additiveRelationship`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.dominanceRelationship`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.outsideChromosome`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.Effects`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.Parameters`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.additiveEffects`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.dominanceEffects`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.gcaEffects`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.generalCombiningAbility`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.expectedCrossAdditive`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.bayesC`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.BayesianSpecification`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.polygenicCovariance`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.polygenicLaw`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.modelPrior`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.predictor`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.residualLaw`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.responseLaw`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.likelihood`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.posterior`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.deviance`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.dic`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.detectionScore`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.StratifiedPermutation`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.permutedPosterior`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.scanMaximum`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.permutationCDF`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.permutationThreshold`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.detected`.
* `WantedExt.Biology.HaplotypeDosageQTLWanted.FitRegularity`.

## Main results

* `WantedExt.Biology.HaplotypeDosageQTLWanted.model_identities` collects the dosage,
  probability, covariance, likelihood, and detection identities.

Source: R. R. Amadeu, P. R. Muñoz, C. Zheng and J. B. Endelman, "QTL mapping in outbred
tetraploid (and diploid) diallel populations", Genetics 219 (2021), iyab124, Equations 1–9
and "Model selection", https://doi.org/10.1093/genetics/iyab124.
-/

@[expose] public section

namespace WantedExt.Biology.HaplotypeDosageQTLWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

abbrev Haplotype (p φ : ℕ) := Fin p × Fin φ
abbrev Genotype (p φ : ℕ) := Sym (Haplotype p φ) φ
abbrev Diplotype (p φ : ℕ) := Sym2 (Haplotype p φ)

structure Diallel where
  parents : ℕ
  ploidy : ℕ
  clones : ℕ
  loci : ℕ
  populations : ℕ
  replicates : Fin clones → ℕ
  covariates : ℕ
  chromosomes : ℕ
  parents_pos : 0 < parents
  ploidy_two : 2 ≤ ploidy
  ploidy_even : Even ploidy
  clones_pos : 0 < clones
  population : Fin clones → Fin populations
  population_surjective : Function.Surjective population
  dam : Fin populations → Fin parents
  sire : Fin populations → Fin parents
  crossingGraph : SimpleGraph (Fin parents)
  crossing_edges : ∀ a b, crossingGraph.Adj a b ↔ a ≠ b ∧
    ∃ q, (dam q = a ∧ sire q = b) ∨ (dam q = b ∧ sire q = a)
  connected : crossingGraph.Connected
  states : Fin populations → Fin loci → Finset (Genotype parents ploidy)
  states_nonempty : ∀ q j, (states q j).Nonempty
  inherited : ∀ q j g, g ∈ states q j → ∀ k ∈ g.toMultiset,
    k.1 = dam q ∨ k.1 = sire q
  f1_balanced : ∀ q j g, g ∈ states q j → dam q ≠ sire q →
    (g.toMultiset.filter (fun k => k.1 = dam q)).card = ploidy / 2
  chromosome : Fin loci → Fin chromosomes
  qtl : Finset (Fin loci)
  scan : Finset (Fin loci)
  scan_nonempty : scan.Nonempty
  relationshipLoci : Finset (Fin loci)
  outside_nonempty : ∀ j ∈ scan,
    (relationshipLoci.filter (fun k => chromosome k ≠ chromosome j)).Nonempty
  covariate : (Σ i : Fin clones, Fin (replicates i)) → Fin covariates → ℝ

abbrev Hap (d : Diallel) := Haplotype d.parents d.ploidy
abbrev Geno (d : Diallel) := Genotype d.parents d.ploidy
abbrev Dip (d : Diallel) := Diplotype d.parents d.ploidy
abbrev Observation (d : Diallel) := Σ i : Fin d.clones, Fin (d.replicates i)

structure InheritancePosterior (d : Diallel) where
  probability : Fin d.clones → Fin d.loci → Geno d → ℝ
  nonneg : ∀ i j g, 0 ≤ probability i j g
  supported : ∀ i j g, g ∉ d.states (d.population i) j → probability i j g = 0
  normalized : ∀ i j, ∑ g ∈ d.states (d.population i) j, probability i j g = 1

noncomputable def genotypeLaw (d : Diallel) (P : InheritancePosterior d)
    (i : Fin d.clones) (j : Fin d.loci) : PMF (Geno d) :=
  PMF.ofFinset (fun g => ENNReal.ofReal (P.probability i j g))
    (d.states (d.population i) j)
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ => P.nonneg i j g), P.normalized]
      simp)
    (fun g hg => by rw [P.supported i j g hg]; simp)

noncomputable def uniformFiniteLaw (K : Type*) [Fintype K] [Nonempty K] : PMF K :=
  PMF.ofFintype (fun _ => (Fintype.card K : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (by simp))

/-- The haplotype at position `r` (counting from 0, `r < ploidy`) of a list ordering of the genotype
`g` (a multiset of `ploidy` haplotypes), the ordering chosen noncomputably. -/
noncomputable def homologAt (d : Diallel) (g : Geno d) (r : Fin d.ploidy) : Hap d :=
  g.toMultiset.toList.get ⟨r.val, by
    simpa only [Multiset.length_toList, Sym.card_coe] using r.isLt⟩

/-- The ordered pairs `(r, s)` of positions, `r, s < ploidy`, with `r < s`. -/
abbrev HomologPair (d : Diallel) :=
  {rs : Fin d.ploidy × Fin d.ploidy // rs.1 < rs.2}

noncomputable def homologLabelLaw (d : Diallel) (P : InheritancePosterior d)
    (i : Fin d.clones) (j : Fin d.loci) : PMF (Hap d) := by
  letI : Nonempty (Fin d.ploidy) :=
    ⟨⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) d.ploidy_two⟩⟩
  exact (genotypeLaw d P i j).bind fun g =>
    (uniformFiniteLaw (Fin d.ploidy)).map (homologAt d g)

noncomputable def diplotypeLabelLaw (d : Diallel) (P : InheritancePosterior d)
    (i : Fin d.clones) (j : Fin d.loci) : PMF (Dip d) := by
  letI : Nonempty (HomologPair d) := ⟨⟨
    (⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) d.ploidy_two⟩,
     ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) d.ploidy_two⟩), by exact Nat.zero_lt_one⟩⟩
  exact (genotypeLaw d P i j).bind fun g =>
    (uniformFiniteLaw (HomologPair d)).map fun rs =>
      s(homologAt d g rs.val.1, homologAt d g rs.val.2)

noncomputable def independentLabelDraws {K : Type*} (p q : PMF K) : PMF (K × K) :=
  p.bind fun k => q.map fun k' => (k, k')

noncomputable def labelEqualityProbability {K : Type*} (p q : PMF K) : ℝ :=
  ((independentLabelDraws p q).toOuterMeasure {kk | kk.1 = kk.2}).toReal

def haplotypeMultiplicity (d : Diallel) (g : Geno d) (k : Hap d) : ℕ :=
  g.toMultiset.count k

def diplotypeMultiplicity (d : Diallel) (g : Geno d) (k : Dip d) : ℕ :=
  (g.toMultiset.powersetCard 2).count k.toMultiset

noncomputable def haplotypeDosage (d : Diallel) (P : InheritancePosterior d)
    (i : Fin d.clones) (j : Fin d.loci) (k : Hap d) : ℝ :=
  ∑ g ∈ d.states (d.population i) j, haplotypeMultiplicity d g k * P.probability i j g

noncomputable def diplotypeDosage (d : Diallel) (P : InheritancePosterior d)
    (i : Fin d.clones) (j : Fin d.loci) (k : Dip d) : ℝ :=
  ∑ g ∈ d.states (d.population i) j, diplotypeMultiplicity d g k * P.probability i j g

noncomputable def epistasisDosage (d : Diallel) (P : InheritancePosterior d)
    (i : Fin d.clones) (j j' : Fin d.loci) (k k' : Hap d) : ℝ :=
  ∑ g ∈ d.states (d.population i) j, ∑ g' ∈ d.states (d.population i) j',
    (haplotypeMultiplicity d g k : ℝ) * haplotypeMultiplicity d g' k' *
      P.probability i j g * P.probability i j' g'

noncomputable def relationship {n l : ℕ} {K : Type*} [Fintype K]
    (W : Fin n → Fin l → K → ℝ) (copies : ℕ) (S : Finset (Fin l)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i i' => (∑ j ∈ S, ∑ k, W i j k * W i' j k) / (copies * S.card)

noncomputable def matchingProbability {n l : ℕ} {K : Type*}
    (law : Fin n → Fin l → PMF K) (S : Finset (Fin l))
    (i i' : Fin n) : ℝ :=
  (∑ j ∈ S, labelEqualityProbability (law i j) (law i' j)) / S.card

noncomputable def additiveRelationship (d : Diallel) (P : InheritancePosterior d)
    (S : Finset (Fin d.loci)) : Matrix (Fin d.clones) (Fin d.clones) ℝ :=
  relationship (haplotypeDosage d P) d.ploidy S

noncomputable def dominanceRelationship (d : Diallel) (P : InheritancePosterior d)
    (S : Finset (Fin d.loci)) : Matrix (Fin d.clones) (Fin d.clones) ℝ :=
  relationship (diplotypeDosage d P) (Nat.choose d.ploidy 2) S

def outsideChromosome (d : Diallel) (j : Fin d.loci) : Finset (Fin d.loci) :=
  d.relationshipLoci.filter (fun k => d.chromosome k ≠ d.chromosome j)

abbrev Effects (d : Diallel) := ℝ × (Fin d.covariates → ℝ) ×
  (Fin d.loci → Hap d → ℝ) × (Fin d.loci → Dip d → ℝ) × (Fin d.parents → ℝ)
abbrev Parameters (d : Diallel) := Effects d × EuclideanSpace ℝ (Bool × Fin d.clones)

def additiveEffects (d : Diallel) (θ : Effects d) : Fin d.loci → Hap d → ℝ := θ.2.2.1
def dominanceEffects (d : Diallel) (θ : Effects d) : Fin d.loci → Dip d → ℝ := θ.2.2.2.1
def gcaEffects (d : Diallel) (θ : Effects d) : Fin d.parents → ℝ := θ.2.2.2.2

noncomputable def generalCombiningAbility (d : Diallel) (α : Fin d.loci → Hap d → ℝ)
    (j : Fin d.loci) (a : Fin d.parents) : ℝ :=
  (∑ r : Fin d.ploidy, α j (a, r)) / d.ploidy

noncomputable def expectedCrossAdditive (d : Diallel) (α : Fin d.loci → Hap d → ℝ)
    (j : Fin d.loci) (q : Fin d.populations) : ℝ :=
  ((∑ r : Fin d.ploidy, α j (d.dam q, r)) +
    (∑ r : Fin d.ploidy, α j (d.sire q, r))) / 2

noncomputable def bayesC (inclusion variance : NNReal) : Measure ℝ :=
  ENNReal.ofReal (1 - (inclusion : ℝ)) • Measure.dirac 0 +
    (inclusion : ENNReal) • gaussianReal 0 variance

structure BayesianSpecification (d : Diallel) where
  residualVariance : NNReal
  additiveVariance : NNReal
  dominanceVariance : NNReal
  gcaVariance : NNReal
  additiveInclusion : Fin d.loci → NNReal
  dominanceInclusion : Fin d.loci → NNReal
  additiveSlabVariance : Fin d.loci → NNReal
  dominanceSlabVariance : Fin d.loci → NNReal
  residual_pos : 0 < residualVariance
  additive_pos : 0 < additiveVariance
  dominance_pos : 0 < dominanceVariance
  gca_pos : 0 < gcaVariance
  additive_inclusion : ∀ j, 0 < additiveInclusion j ∧ additiveInclusion j < 1
  dominance_inclusion : ∀ j, 0 < dominanceInclusion j ∧ dominanceInclusion j < 1
  additive_slab_pos : ∀ j, 0 < additiveSlabVariance j
  dominance_slab_pos : ∀ j, 0 < dominanceSlabVariance j
  qtlPrior : Measure (Effects d)
  nullPrior : Measure (Effects d)
  qtl_probability : IsProbabilityMeasure qtlPrior
  null_probability : IsProbabilityMeasure nullPrior
  additive_marginal : ∀ j k, Measure.map (fun θ => additiveEffects d θ j k) qtlPrior =
    bayesC (additiveInclusion j) (additiveSlabVariance j)
  dominance_marginal : ∀ j k, Measure.map (fun θ => dominanceEffects d θ j k) qtlPrior =
    bayesC (dominanceInclusion j) (dominanceSlabVariance j)
  zero_sums : ∀ᵐ θ ∂qtlPrior, ∀ j,
    (∑ k, additiveEffects d θ j k) = 0 ∧ (∑ k, dominanceEffects d θ j k) = 0
  null_gca : Measure.map (gcaEffects d) nullPrior =
    Measure.pi (fun _ : Fin d.parents => gaussianReal 0 gcaVariance)
  common_nuisance : Measure.map (fun θ : Effects d => (θ.1, θ.2.1)) qtlPrior =
    Measure.map (fun θ : Effects d => (θ.1, θ.2.1)) nullPrior

noncomputable def polygenicCovariance (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (j : Fin d.loci) :
    Matrix (Bool × Fin d.clones) (Bool × Fin d.clones) ℝ :=
  fun x y => if x.1 = y.1 then
    if x.1 then (b.dominanceVariance : ℝ) *
      dominanceRelationship d P (outsideChromosome d j) x.2 y.2
    else (b.additiveVariance : ℝ) *
      additiveRelationship d P (outsideChromosome d j) x.2 y.2
  else 0

noncomputable def polygenicLaw (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (j : Fin d.loci) :
    Measure (EuclideanSpace ℝ (Bool × Fin d.clones)) :=
  multivariateGaussian 0 (polygenicCovariance d P b j)

noncomputable def modelPrior (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (j : Fin d.loci) (qtl : Bool) : Measure (Parameters d) :=
  (if qtl then b.qtlPrior else b.nullPrior).prod (polygenicLaw d P b j)

noncomputable def predictor (d : Diallel) (P : InheritancePosterior d)
    (Q : Finset (Fin d.loci)) (qtl : Bool) (θ : Parameters d) (it : Observation d) : ℝ :=
  θ.1.1 + (∑ r, d.covariate it r * θ.1.2.1 r) +
    (if qtl then
      (∑ j ∈ Q, ∑ k, haplotypeDosage d P it.1 j k * additiveEffects d θ.1 j k) +
        (∑ j ∈ Q, ∑ k, diplotypeDosage d P it.1 j k * dominanceEffects d θ.1 j k)
    else (d.ploidy : ℝ) / 2 * (gcaEffects d θ.1 (d.dam (d.population it.1)) +
      gcaEffects d θ.1 (d.sire (d.population it.1)))) +
    θ.2.ofLp (false, it.1) + θ.2.ofLp (true, it.1)

noncomputable def residualLaw (d : Diallel) (b : BayesianSpecification d) :
    Measure (Observation d → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 b.residualVariance)

noncomputable def responseLaw (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (Q : Finset (Fin d.loci)) (qtl : Bool)
    (θ : Parameters d) : Measure (Observation d → ℝ) :=
  (residualLaw d b).map (fun ε it => predictor d P Q qtl θ it + ε it)

noncomputable def likelihood (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (Q : Finset (Fin d.loci)) (qtl : Bool)
    (y : Observation d → ℝ) (θ : Parameters d) : ℝ :=
  ∏ it, gaussianPDFReal (predictor d P Q qtl θ it) b.residualVariance (y it)

noncomputable def posterior (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (j : Fin d.loci) (qtl : Bool)
    (y : Observation d → ℝ) : Measure (Parameters d) :=
  let ν := modelPrior d P b j qtl
  let L := fun θ => ENNReal.ofReal (likelihood d P b (insert j d.qtl) qtl y θ)
  (∫⁻ θ, L θ ∂ν)⁻¹ • ν.withDensity L

noncomputable def deviance (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (j : Fin d.loci) (qtl : Bool)
    (y : Observation d → ℝ) (θ : Parameters d) : ℝ :=
  -2 * Real.log (likelihood d P b (insert j d.qtl) qtl y θ)

noncomputable def dic (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (j : Fin d.loci) (qtl : Bool)
    (y : Observation d → ℝ) : ℝ :=
  let ν := posterior d P b j qtl y
  2 * (∫ θ, deviance d P b j qtl y θ ∂ν) -
    deviance d P b j qtl y (∫ θ, θ ∂ν)

noncomputable def detectionScore (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (j : Fin d.loci) (y : Observation d → ℝ) : ℝ :=
  dic d P b j false y - dic d P b j true y

abbrev StratifiedPermutation (d : Diallel) :=
  {π : Equiv.Perm (Fin d.clones) // ∀ i, d.population (π i) = d.population i}

def permutedPosterior (d : Diallel) (P : InheritancePosterior d)
    (π : StratifiedPermutation d) : InheritancePosterior d where
  probability i j g := P.probability (π.val i) j g
  nonneg i j g := P.nonneg (π.val i) j g
  supported i j g hg := P.supported (π.val i) j g (by simpa only [π.property i] using hg)
  normalized i j := by simpa only [π.property i] using P.normalized (π.val i) j

noncomputable def scanMaximum (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (y : Observation d → ℝ) : ℝ :=
  (d.scan.image (fun j => detectionScore d P b j y)).max'
    (d.scan_nonempty.image _)

noncomputable def permutationCDF (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (y : Observation d → ℝ) (a : ℝ) : ℝ := by
  classical
  exact (∑ π : StratifiedPermutation d,
    if scanMaximum d (permutedPosterior d P π) b y ≤ a then (1 : ℝ) else 0) /
      Fintype.card (StratifiedPermutation d)

noncomputable def permutationThreshold (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (y : Observation d → ℝ) (level : ℝ) : ℝ :=
  sInf {a | 1 - level ≤ permutationCDF d P b y a}

noncomputable def detected (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (y : Observation d → ℝ) (level : ℝ)
    (j : Fin d.loci) : Prop :=
  j ∈ d.scan ∧ permutationThreshold d P b y level < detectionScore d P b j y

structure FitRegularity (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (y : Observation d → ℝ) : Prop where
  evidence : ∀ π : StratifiedPermutation d, ∀ j ∈ d.scan, ∀ qtl : Bool,
    let Pπ := permutedPosterior d P π
    let ν := modelPrior d Pπ b j qtl
    let L := fun θ => ENNReal.ofReal (likelihood d Pπ b (insert j d.qtl) qtl y θ)
    0 < ∫⁻ θ, L θ ∂ν ∧ (∫⁻ θ, L θ ∂ν) < ⊤
  mean : ∀ π : StratifiedPermutation d, ∀ j ∈ d.scan, ∀ qtl : Bool,
    Integrable (fun θ : Parameters d => θ) (posterior d (permutedPosterior d P π) b j qtl y)
  deviance_integrable : ∀ π : StratifiedPermutation d, ∀ j ∈ d.scan, ∀ qtl : Bool,
    Integrable (deviance d (permutedPosterior d P π) b j qtl y)
      (posterior d (permutedPosterior d P π) b j qtl y)

private theorem haplotype_total (d : Diallel) (P : InheritancePosterior d)
    (i : Fin d.clones) (j : Fin d.loci) :
    (∑ k, haplotypeDosage d P i j k) = d.ploidy := by
  classical
  simp only [haplotypeDosage]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have hc (g : Geno d) : (∑ k : Hap d, (haplotypeMultiplicity d g k : ℝ)) = d.ploidy := by
    exact_mod_cast (Multiset.sum_count_eq_card (m := g.toMultiset)
      (s := Finset.univ) (by simp)).trans (Sym.card_coe)
  simp_rw [hc, ← Finset.mul_sum, P.normalized, mul_one]

private theorem sym2_multiset_coe (K : Type*) (k : Sym2 K) :
    ((Sym2.equivMultiset K) k).val = k.toMultiset := by
  induction k using Sym2.inductionOn
  rfl

private theorem diplotype_count_total (d : Diallel) (g : Geno d) :
    (∑ k : Dip d, diplotypeMultiplicity d g k) = Nat.choose d.ploidy 2 := by
  classical
  have hi : Function.Injective (fun k : Dip d => k.toMultiset) := by
    intro a b hab
    exact (Sym2.equivMultiset (Hap d)).injective (Subtype.ext (by
      simpa only [sym2_multiset_coe] using hab))
  have hs : ∀ m ∈ g.toMultiset.powersetCard 2,
      m ∈ Finset.univ.image (fun k : Dip d => k.toMultiset) := by
    intro m hm
    let m' : {m : Multiset (Hap d) // m.card = 2} :=
      ⟨m, (Multiset.mem_powersetCard.mp hm).2⟩
    refine Finset.mem_image.mpr ⟨(Sym2.equivMultiset (Hap d)).symm m',
      Finset.mem_univ _, ?_⟩
    simpa only [sym2_multiset_coe] using
      congrArg Subtype.val ((Sym2.equivMultiset (Hap d)).apply_symm_apply m')
  unfold diplotypeMultiplicity
  calc
    _ = ∑ m ∈ Finset.univ.image (fun k : Dip d => k.toMultiset),
        (g.toMultiset.powersetCard 2).count m :=
      (Finset.sum_image (f := fun m => (g.toMultiset.powersetCard 2).count m)
        (s := Finset.univ) (g := fun k : Dip d => k.toMultiset) hi.injOn).symm
    _ = _ := by
      rw [Multiset.sum_count_eq_card hs, Multiset.card_powersetCard, Sym.card_coe]

private theorem diplotype_total (d : Diallel) (P : InheritancePosterior d)
    (i : Fin d.clones) (j : Fin d.loci) :
    (∑ k, diplotypeDosage d P i j k) = Nat.choose d.ploidy 2 := by
  classical
  simp only [diplotypeDosage]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have hc (g : Geno d) : (∑ k : Dip d, (diplotypeMultiplicity d g k : ℝ)) =
      Nat.choose d.ploidy 2 := by
    exact_mod_cast diplotype_count_total d g
  simp_rw [hc, ← Finset.mul_sum, P.normalized, mul_one]

open scoped Matrix in
private theorem relationship_psd {n l : ℕ} {K : Type*} [Fintype K]
    (W : Fin n → Fin l → K → ℝ) (copies : ℕ) (S : Finset (Fin l)) :
    (relationship W copies S).PosSemidef := by
  classical
  let A (j : Fin l) : Matrix (Fin n) K ℝ := fun i k => W i j k
  have hg : (∑ j ∈ S, A j * (A j).conjTranspose).PosSemidef :=
    Matrix.posSemidef_sum S (fun j _ => Matrix.posSemidef_self_mul_conjTranspose (A j))
  have he : relationship W copies S =
      ((copies * S.card : ℝ)⁻¹) • (∑ j ∈ S, A j * (A j).conjTranspose) := by
    ext i i'
    change (∑ j ∈ S, ∑ k, W i j k * W i' j k) / (copies * S.card) =
      (copies * S.card : ℝ)⁻¹ * (∑ j ∈ S, A j * (A j).conjTranspose) i i'
    rw [div_eq_mul_inv, mul_comm, Matrix.sum_apply]
    congr 1
  rw [he]
  exact hg.smul (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

open scoped Matrix in
private theorem polygenic_psd (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (j : Fin d.loci) :
    (polygenicCovariance d P b j).PosSemidef := by
  classical
  let A : Matrix (Fin d.clones) (Fin d.clones) ℝ :=
    (b.additiveVariance : ℝ) • additiveRelationship d P (outsideChromosome d j)
  let D : Matrix (Fin d.clones) (Fin d.clones) ℝ :=
    (b.dominanceVariance : ℝ) • dominanceRelationship d P (outsideChromosome d j)
  let f (x : Bool × Fin d.clones) : Fin d.clones → ℝ :=
    fun i => if x.1 = false ∧ x.2 = i then 1 else 0
  let g (x : Bool × Fin d.clones) : Fin d.clones → ℝ :=
    fun i => if x.1 = true ∧ x.2 = i then 1 else 0
  have hA : A.PosSemidef :=
    (relationship_psd _ _ _).smul (NNReal.coe_nonneg b.additiveVariance)
  have hD : D.PosSemidef :=
    (relationship_psd _ _ _).smul (NNReal.coe_nonneg b.dominanceVariance)
  have he : polygenicCovariance d P b j =
      (Matrix.of f * A * (Matrix.of f).conjTranspose) +
        (Matrix.of g * D * (Matrix.of g).conjTranspose) := by
    ext ⟨x, i⟩ ⟨z, k⟩
    cases x <;> cases z <;>
      simp [polygenicCovariance, Matrix.mul_apply, f, g, A, D, Finset.sum_ite_eq]
  rw [he]
  exact (hA.mul_mul_conjTranspose_same _).add (hD.mul_mul_conjTranspose_same _)

private theorem finite_quantile (K : Type*) [Fintype K] [Nonempty K]
    (f : K → ℝ) (c : ℝ) (hc : 0 < c ∧ c < 1) :
    let F := fun a => (∑ k, if f k ≤ a then (1 : ℝ) else 0) / Fintype.card K
    c ≤ F (sInf {a | c ≤ F a}) := by
  classical
  intro F
  let T := Finset.univ.image f
  have hT : T.Nonempty := Finset.univ_nonempty.image f
  have hm : F (T.max' hT) = 1 := by
    have hle (k : K) : f k ≤ T.max' hT :=
      Finset.le_max' T (f k) (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    simp [F, hle, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  let U := T.filter (fun a => c ≤ F a)
  have hU : U.Nonempty :=
    ⟨T.max' hT, Finset.mem_filter.mpr ⟨Finset.max'_mem T hT, by rw [hm]; exact hc.2.le⟩⟩
  let q := U.min' hU
  have hq : c ≤ F q := (Finset.mem_filter.mp (Finset.min'_mem U hU)).2
  have hl : ∀ a, c ≤ F a → q ≤ a := by
    intro a ha
    have he : ∃ k, f k ≤ a := by
      by_contra h
      have hz : F a = 0 := by
        have hn (k : K) : ¬ f k ≤ a := fun hk => h ⟨k, hk⟩
        simp [F, hn]
      exact (not_le_of_gt hc.1) (hz ▸ ha)
    let B := T.filter (fun t => t ≤ a)
    obtain ⟨k, hk⟩ := he
    have hB : B.Nonempty := ⟨f k, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hk⟩⟩
    let t := B.max' hB
    have ht : t ≤ a := (Finset.mem_filter.mp (Finset.max'_mem B hB)).2
    have heq : F t = F a := by
      have hi (k : K) : f k ≤ t ↔ f k ≤ a := by
        refine ⟨fun h => h.trans ht, fun h => ?_⟩
        exact Finset.le_max' B (f k) (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, h⟩)
      simp only [F, hi]
    have htU : t ∈ U := Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.max'_mem B hB)).1, heq ▸ ha⟩
    exact (Finset.min'_le U t htU).trans ht
  have hleast : IsLeast {a | c ≤ F a} q := ⟨hq, fun a ha => hl a ha⟩
  rw [hleast.csInf_eq]
  exact hq

private theorem permutation_quantile (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (y : Observation d → ℝ) (level : ℝ)
    (hlevel : 0 < level ∧ level < 1) :
    1 - level ≤ permutationCDF d P b y (permutationThreshold d P b y level) := by
  classical
  let : Nonempty (StratifiedPermutation d) :=
    ⟨⟨Equiv.refl _, fun _ => rfl⟩⟩
  apply finite_quantile (StratifiedPermutation d)
    (fun π => scanMaximum d (permutedPosterior d P π) b y) (1 - level)
  exact ⟨sub_pos.mpr hlevel.2, sub_lt_self _ hlevel.1⟩

private theorem response_density (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (Q : Finset (Fin d.loci)) (qtl : Bool)
    (θ : Parameters d) : responseLaw d P b Q qtl θ =
      volume.withDensity (fun y => ENNReal.ofReal (likelihood d P b Q qtl y θ)) := by
  classical
  let m := predictor d P Q qtl θ
  have hv : b.residualVariance ≠ 0 := ne_of_gt b.residual_pos
  have hi (it : Observation d) (s : Set ℝ) :
      Integrable (gaussianPDFReal (m it) b.residualVariance) (volume.restrict s) :=
    (integrable_gaussianPDFReal _ _).restrict
  have hm (it : Observation d) : Measurable (fun x : ℝ => m it + x) :=
    measurable_const.add measurable_id
  have hmap : responseLaw d P b Q qtl θ =
      Measure.pi (fun it => gaussianReal (m it) b.residualVariance) := by
    unfold responseLaw residualLaw
    rw [Measure.pi_map_pi (fun it => (hm it).aemeasurable)]
    simp only [gaussianReal_map_const_add, zero_add, m]
  rw [hmap]
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ y in Set.univ.pi s,
    ENNReal.ofReal (∏ it, gaussianPDFReal (m it) b.residualVariance (y it))) = _
  rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_fintype_prod_eq_prod]
    rw [ENNReal.ofReal_prod_of_nonneg]
    · apply Finset.prod_congr rfl
      intro it hit
      rw [gaussianReal_of_var_ne_zero _ hv, withDensity_apply _ (hs it), gaussianPDF_def]
      exact ofReal_integral_eq_lintegral_ofReal (hi it (s it))
        (Filter.Eventually.of_forall (fun _ => gaussianPDFReal_nonneg _ _ _))
    · intro it hit
      exact integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _)
  · exact Integrable.fintype_prod (fun it => hi it (s it))
  · exact Filter.Eventually.of_forall (fun _ =>
      Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _))

private theorem uniform_map_real (K L : Type*) [Fintype K] [Nonempty K]
    [DecidableEq L] (f : K → L) (k : L) :
    ((uniformFiniteLaw K).map f k).toReal =
      ((Finset.univ.filter (fun r => f r = k)).card : ℝ) / Fintype.card K := by
  classical
  simp only [PMF.map_apply, uniformFiniteLaw, PMF.ofFintype_apply, tsum_fintype]
  have he : (∑ a : K, if k = f a then (Fintype.card K : ℝ≥0∞)⁻¹ else 0) =
      ((Finset.univ.filter (fun r => f r = k)).card : ℝ≥0∞) / Fintype.card K := by
    rw [← Finset.sum_filter]
    simp [eq_comm, div_eq_mul_inv]
  calc
    _ = (((Finset.univ.filter (fun r => f r = k)).card : ℝ≥0∞) /
        Fintype.card K).toReal := by
      apply congrArg ENNReal.toReal
      trans ∑ a : K, if k = f a then (Fintype.card K : ℝ≥0∞)⁻¹ else 0
      · apply Finset.sum_congr rfl
        intro a ha
        by_cases h : k = f a <;> simp only [h, ite_true, ite_false]
      · exact he
    _ = _ := by rw [ENNReal.toReal_div]; simp

private def positionPair (d : Diallel) (rs : HomologPair d) : Multiset (Fin d.ploidy) :=
  {rs.val.1, rs.val.2}

private theorem positionPair_injective (d : Diallel) :
    Function.Injective (positionPair d) := by
  intro a b h
  have he : s(a.val.1, a.val.2) = s(b.val.1, b.val.2) := by
    apply (Sym2.equivMultiset (Fin d.ploidy)).injective
    apply Subtype.ext
    simp only [sym2_multiset_coe, Sym2.toMultiset, Sym2.lift_mk,
      ← Multiset.cons_coe, Multiset.coe_nil, Multiset.cons_zero]
    exact h
  rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Subtype.ext (Prod.ext h₁ h₂)
  · have hb : a.val.2 < a.val.1 := by simpa only [h₁, h₂] using b.property
    exact (lt_asymm a.property hb).elim

private theorem position_pairs (d : Diallel) :
    (Finset.univ : Finset (Fin d.ploidy)).val.powersetCard 2 =
      (Finset.univ : Finset (HomologPair d)).val.map (positionPair d) := by
  classical
  apply (Multiset.Nodup.ext (Finset.univ.nodup.powersetCard)
    (Finset.univ.nodup.map (positionPair_injective d))).mpr
  intro m
  rw [Multiset.mem_powersetCard, Multiset.mem_map]
  constructor
  · rintro ⟨hm, hcard⟩
    obtain ⟨r, s, rfl⟩ := Multiset.card_eq_two.mp hcard
    have hne : r ≠ s := by
      have hn := (Multiset.nodup_of_le hm Finset.univ.nodup)
      have hn' : (r ::ₘ {s}).Nodup := hn
      exact fun h => (Multiset.nodup_cons.mp hn').1
        (by simp only [Multiset.mem_singleton]; exact h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨⟨(r, s), h⟩, Finset.mem_univ _, rfl⟩
    · refine ⟨⟨(s, r), h⟩, Finset.mem_univ _, ?_⟩
      exact Multiset.pair_comm _ _
  · rintro ⟨rs, hrs, rfl⟩
    constructor
    · apply (Multiset.le_iff_subset (by
        simp only [positionPair, Multiset.insert_eq_cons, Multiset.nodup_cons,
          Multiset.mem_singleton,
          Multiset.nodup_singleton, and_true]
        exact ne_of_lt rs.property)).mpr
      intro r hr
      exact Finset.mem_univ r
    · simp [positionPair]

private theorem homolog_multiset (d : Diallel) (g : Geno d) :
    (Finset.univ : Finset (Fin d.ploidy)).val.map (homologAt d g) = g.toMultiset := by
  have he : List.ofFn (homologAt d g) = g.toMultiset.toList := by
    apply List.ext_get
    · simp
    · intro n hn hn'
      simp [homologAt]
  rw [Fin.univ_val_map, he, Multiset.coe_toList]

open scoped Classical in
private theorem diplotype_count (d : Diallel) (g : Geno d) (k : Dip d) :
    (Finset.univ.filter (fun rs : HomologPair d =>
      s(homologAt d g rs.val.1, homologAt d g rs.val.2) = k)).card =
      diplotypeMultiplicity d g k := by
  classical
  have he : (g.toMultiset.powersetCard 2) =
      (Finset.univ : Finset (HomologPair d)).val.map
        (fun rs => s(homologAt d g rs.val.1, homologAt d g rs.val.2).toMultiset) := by
    rw [← homolog_multiset d g, Multiset.powersetCard_map, position_pairs, Multiset.map_map]
    apply congrArg (fun f => (Finset.univ : Finset (HomologPair d)).val.map f)
    funext rs
    simp only [Function.comp_apply, positionPair, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton,
      Sym2.toMultiset, Sym2.lift_mk, ← Multiset.cons_coe, Multiset.coe_nil, Multiset.cons_zero]
  unfold diplotypeMultiplicity
  rw [he, Multiset.count_map]
  have hi : Function.Injective (fun k : Dip d => k.toMultiset) := by
    intro a b hab
    exact (Sym2.equivMultiset (Hap d)).injective (Subtype.ext (by
      simpa only [sym2_multiset_coe] using hab))
  simp only [hi.eq_iff, eq_comm]
  rfl

open scoped Classical in
private theorem homolog_count (d : Diallel) (g : Geno d) (k : Hap d) :
    (Finset.univ.filter (fun r => homologAt d g r = k)).card =
      haplotypeMultiplicity d g k := by
  classical
  have he : List.ofFn (homologAt d g) = g.toMultiset.toList := by
    apply List.ext_get
    · simp
    · intro n hn hn'
      simp [homologAt]
  have h := List.countP_ofFn (homologAt d g) (fun x : Hap d => x == k)
  rw [he, ← List.count_eq_countP] at h
  have hc : g.toMultiset.toList.count k = haplotypeMultiplicity d g k := by
    exact (Multiset.coe_count k g.toMultiset.toList).symm.trans
      (congrArg (Multiset.count k) (Multiset.coe_toList g.toMultiset))
  rw [hc] at h
  simpa only [beq_iff_eq] using h.symm

private theorem homolog_probability (d : Diallel) (P : InheritancePosterior d)
    (i : Fin d.clones) (j : Fin d.loci) (k : Hap d) :
    (homologLabelLaw d P i j k).toReal = haplotypeDosage d P i j k / d.ploidy := by
  classical
  let : Nonempty (Fin d.ploidy) :=
    ⟨⟨0, lt_of_lt_of_le (by decide : 0 < 2) d.ploidy_two⟩⟩
  simp only [homologLabelLaw, PMF.bind_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun g _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul, uniform_map_real]
  have hcount (g : Geno d) :
      ((Finset.univ.filter (fun r => homologAt d g r = k)).card : ℝ) =
        haplotypeMultiplicity d g k := by
    exact_mod_cast homolog_count d g k
  simp only [Fintype.card_fin]
  calc
    _ = ∑ g : Geno d, (genotypeLaw d P i j g).toReal *
        ((haplotypeMultiplicity d g k : ℝ) / d.ploidy) := by
      apply Finset.sum_congr rfl
      intro g hg
      apply congrArg (fun t : ℝ => (genotypeLaw d P i j g).toReal * (t / d.ploidy))
      convert hcount g using 1
    _ = _ := by
      simp only [genotypeLaw, PMF.ofFinset_apply, ENNReal.toReal_ofReal (P.nonneg i j _)]
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div]
      unfold haplotypeDosage
      apply congrArg (fun x : ℝ => x / d.ploidy)
      rw [← Finset.sum_subset (Finset.subset_univ _)
        (fun g _ hg => by rw [P.supported i j g hg]; simp)]
      apply Finset.sum_congr rfl
      intro g hg
      ring

private theorem diplotype_probability (d : Diallel) (P : InheritancePosterior d)
    (i : Fin d.clones) (j : Fin d.loci) (k : Dip d) :
    (diplotypeLabelLaw d P i j k).toReal =
      diplotypeDosage d P i j k / Nat.choose d.ploidy 2 := by
  classical
  let : Nonempty (HomologPair d) := ⟨⟨
    (⟨0, lt_of_lt_of_le (by decide : 0 < 2) d.ploidy_two⟩,
     ⟨1, lt_of_lt_of_le (by decide : 1 < 2) d.ploidy_two⟩), Nat.zero_lt_one⟩⟩
  have hc : Fintype.card (HomologPair d) = Nat.choose d.ploidy 2 := by
    simp only [HomologPair, Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]
  simp only [diplotypeLabelLaw, PMF.bind_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun g _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul, uniform_map_real]
  have hcount (g : Geno d) :
      ((Finset.univ.filter (fun r : HomologPair d =>
        s(homologAt d g r.val.1, homologAt d g r.val.2) = k)).card : ℝ) =
          diplotypeMultiplicity d g k := by
    exact_mod_cast diplotype_count d g k
  rw [hc]
  calc
    _ = ∑ g : Geno d, (genotypeLaw d P i j g).toReal *
        ((diplotypeMultiplicity d g k : ℝ) / Nat.choose d.ploidy 2) := by
      apply Finset.sum_congr rfl
      intro g hg
      apply congrArg (fun t : ℝ => (genotypeLaw d P i j g).toReal *
        (t / Nat.choose d.ploidy 2))
      convert hcount g using 1
    _ = _ := by
      simp only [genotypeLaw, PMF.ofFinset_apply, ENNReal.toReal_ofReal (P.nonneg i j _)]
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div]
      unfold diplotypeDosage
      apply congrArg (fun x : ℝ => x / Nat.choose d.ploidy 2)
      rw [← Finset.sum_subset (Finset.subset_univ _)
        (fun g _ hg => by rw [P.supported i j g hg]; simp)]
      apply Finset.sum_congr rfl
      intro g hg
      ring

private theorem independent_labels_apply (K : Type*) [Finite K]
    (p q : PMF K) (a b : K) :
    independentLabelDraws p q (a, b) = p a * q b := by
  let : Fintype K := Fintype.ofFinite K
  classical
  simp [independentLabelDraws, PMF.bind_apply, PMF.map_apply, tsum_fintype,
    Prod.mk.injEq, ite_and, Finset.sum_ite_irrel]

private theorem label_equality (K : Type*) [Fintype K] (p q : PMF K) :
    labelEqualityProbability p q = ∑ k, (p k).toReal * (q k).toReal := by
  classical
  unfold labelEqualityProbability
  simp only [PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, independent_labels_apply]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [ENNReal.toReal_sum (fun k _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top p k) (PMF.apply_ne_top q k))]
  simp only [ENNReal.toReal_mul]

private theorem relationship_matching {n l : ℕ} (K : Type*) [Fintype K]
    (W : Fin n → Fin l → K → ℝ) (law : Fin n → Fin l → PMF K)
    (copies : ℕ) (hcopies : 0 < copies)
    (hlaw : ∀ i j k, (law i j k).toReal = W i j k / copies)
    (S : Finset (Fin l)) (hS : S.Nonempty) (i i' : Fin n) :
    relationship W copies S i i' =
      (copies : ℝ) * matchingProbability law S i i' := by
  classical
  have hc : (copies : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcopies)
  have hs : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS.card_pos)
  unfold relationship matchingProbability
  simp_rw [label_equality K, hlaw, div_mul_div_comm, ← Finset.sum_div]
  field_simp

private theorem epistasis_product (d : Diallel) (P : InheritancePosterior d)
    (i : Fin d.clones) (j j' : Fin d.loci) (k k' : Hap d) :
    epistasisDosage d P i j j' k k' =
      haplotypeDosage d P i j k * haplotypeDosage d P i j' k' := by
  classical
  simp only [epistasisDosage, haplotypeDosage]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g hg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g' hg'
  ring

private theorem cross_additive (d : Diallel) (α : Fin d.loci → Hap d → ℝ)
    (j : Fin d.loci) (q : Fin d.populations) :
    expectedCrossAdditive d α j q = (d.ploidy : ℝ) / 2 *
      (generalCombiningAbility d α j (d.dam q) +
        generalCombiningAbility d α j (d.sire q)) := by
  have hp : (d.ploidy : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) d.ploidy_two))
  unfold expectedCrossAdditive generalCombiningAbility
  field_simp

/-- Haplotype-dosage QTL regression and posterior IBD relationships for a connected diallel.
Finite inheritance-restricted multiset states have normalized inheritance-HMM posteriors.
A random homolog label is obtained by drawing a genotype and then a uniform homolog position;
a random diplotype label instead uses a uniform unordered pair of distinct positions.
Distinct positions retain their multiplicity even when their labels agree. Two clones' labels
are drawn independently, including when the clone indices coincide.
The Gaussian residual law, common nuisance prior, Gaussian GCA null, and chromosome-excluded
Gaussian polygenic law define both fits and their posterior DIC scores. BayesC marginals are
specified by a supplied joint prior with exact zero sums; independence of constrained effects
is not assumed. Positive variances, nontrivial inclusion probabilities, even ploidy at least two,
nonempty scan/averaging sets, a level strictly between 0 and 1, and, for every stratified
permutation, scanned locus and fit, a positive finite marginal likelihood and an integrable
posterior mean and deviance are explicit conditions. Measurements and their covariates use arbitrary
finite clone-specific counts. Stratified permutations shuffle genotype posteriors within populations
while fixing responses and the observation design, and recompute posterior-dependent polygenic
relationships for each fit. The epistasis dosage uses the displayed product of single-locus
posteriors. The wanted claims: (1) at each clone and locus the haplotype dosages sum to the ploidy
`φ` and the diplotype dosages to `φ choose 2`; (2) the random homolog label is haplotype `k` with
probability (dosage of `k`)`/φ`, and the random diplotype label is `kk'` with probability (dosage of
`kk'`)`/(φ choose 2)`; (3) the two-locus epistasis dosage is the product of the two single-locus
haplotype dosages; (4) for any additive effects, the expected additive value of a cross is `φ/2`
times the sum of the general combining abilities (mean haplotype effects) of its dam and sire; (5)
for every nonempty locus set `S`, the additive and dominance relationship matrices over `S` are
positive semidefinite and equal `φ`, respectively `φ choose 2`, times the mean over `S` of the
probability that independent homolog (respectively diplotype) labels of the two clones agree; (6) at
each scanned locus the polygenic covariance matrix is positive semidefinite and is the covariance of
the polygenic Gaussian law; (7) each fit's response law has the Gaussian likelihood as its density;
(8) the permutation distribution function of the scan maximum is at least `1 - level` at the
permutation threshold; (9) a locus is detected exactly when it is scanned and `DIC(null) - DIC(QTL)`
exceeds the threshold.

Source: R. R. Amadeu, P. R. Muñoz, C. Zheng and J. B. Endelman, "QTL mapping in outbred
tetraploid (and diploid) diallel populations", Genetics 219 (2021), iyab124, Equations 1–9
and "Model selection", https://doi.org/10.1093/genetics/iyab124. The source states the dosages, the
model and the relationship matrices, with `A` and `D` read as `φ` and `φ choose 2` times IBD
probabilities (Equations 2–9). The source does not prove claims (1), (4), (6), (7) or (8), or the
positive semidefiniteness in (5). In the source the BayesC mixing probabilities and the variances
carry priors, the genome scan's alternative is the additive model (Equation 1), polygenic
relationships average the chromosomes that contain no QTL, and permutations shuffle phenotypes
within each F1 population; here the hyperparameters are fixed, the QTL fit also has digenic
dominance and a dominance polygenic effect, only the scanned locus's chromosome is left out, and
genotype posteriors are shuffled. -/
public theorem model_identities (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (y : Observation d → ℝ) (level : ℝ)
    (hlevel : 0 < level ∧ level < 1) (hfit : FitRegularity d P b y) :
    (∀ i j, (∑ k, haplotypeDosage d P i j k) = d.ploidy ∧
      (∑ k, diplotypeDosage d P i j k) = Nat.choose d.ploidy 2) ∧
    (∀ i j, (∀ k, (homologLabelLaw d P i j k).toReal =
      haplotypeDosage d P i j k / d.ploidy) ∧
      (∀ k, (diplotypeLabelLaw d P i j k).toReal =
        diplotypeDosage d P i j k / Nat.choose d.ploidy 2)) ∧
    (∀ i j j' k k', epistasisDosage d P i j j' k k' =
      haplotypeDosage d P i j k * haplotypeDosage d P i j' k') ∧
    (∀ α j q, expectedCrossAdditive d α j q = (d.ploidy : ℝ) / 2 *
      (generalCombiningAbility d α j (d.dam q) + generalCombiningAbility d α j (d.sire q))) ∧
    (∀ (S : Finset (Fin d.loci)), S.Nonempty →
      (additiveRelationship d P S).PosSemidef ∧ (dominanceRelationship d P S).PosSemidef ∧
      ∀ i i', additiveRelationship d P S i i' = (d.ploidy : ℝ) *
        matchingProbability (homologLabelLaw d P) S i i' ∧
        dominanceRelationship d P S i i' = (Nat.choose d.ploidy 2 : ℝ) *
          matchingProbability (diplotypeLabelLaw d P) S i i') ∧
    (∀ j ∈ d.scan, (polygenicCovariance d P b j).PosSemidef ∧
      ∀ x z, covariance (fun u => u.ofLp x) (fun u => u.ofLp z) (polygenicLaw d P b j) =
        polygenicCovariance d P b j x z) ∧
    (∀ Q qtl θ, responseLaw d P b Q qtl θ =
      volume.withDensity (fun y => ENNReal.ofReal (likelihood d P b Q qtl y θ))) ∧
    (1 - level ≤ permutationCDF d P b y (permutationThreshold d P b y level)) ∧
    (∀ j, detected d P b y level j ↔ j ∈ d.scan ∧
      permutationThreshold d P b y level < dic d P b j false y - dic d P b j true y)
     := by
  cases hfit
  refine ⟨?_, ?_, epistasis_product d P, cross_additive d, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact ⟨haplotype_total d P i j, diplotype_total d P i j⟩
  · intro i j
    exact ⟨homolog_probability d P i j, diplotype_probability d P i j⟩
  · intro S hS
    refine ⟨relationship_psd _ _ _, relationship_psd _ _ _, ?_⟩
    intro i i'
    refine ⟨relationship_matching (Hap d) _ _ d.ploidy
      (lt_of_lt_of_le (by decide : 0 < 2) d.ploidy_two)
      (homolog_probability d P) S hS i i', ?_⟩
    exact relationship_matching (Dip d) _ _ (Nat.choose d.ploidy 2)
      (Nat.choose_pos d.ploidy_two) (diplotype_probability d P) S hS i i'
  · intro j hj
    refine ⟨polygenic_psd d P b j, ?_⟩
    exact fun x z => covariance_eval_multivariateGaussian (polygenic_psd d P b j) x z
  · exact response_density d P b
  · exact permutation_quantile d P b y level hlevel
  · intro j
    rfl

end WantedExt.Biology.HaplotypeDosageQTLWanted
