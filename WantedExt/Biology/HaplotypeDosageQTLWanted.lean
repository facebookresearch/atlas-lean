/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Moments.Covariance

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

-- Number of copies in a tetraploid genotype whose haplotype came from parent `a`.
def tetraploidParentCopies {p : ℕ} (g : Genotype p 4) (a : Fin p) : ℕ :=
  (g.toMultiset.filter fun k => k.1 = a).card

-- The full biparental tetraploid F1 enumeration: two copies from each named parent.
def fullTetraploidF1States {p : ℕ} (dam sire : Fin p) : Finset (Genotype p 4) :=
  Finset.univ.filter fun g =>
    tetraploidParentCopies g dam = 2 ∧ tetraploidParentCopies g sire = 2

-- The full selfed tetraploid S1 enumeration: all four copies from the named parent.
def fullTetraploidS1States {p : ℕ} (parent : Fin p) : Finset (Genotype p 4) :=
  Finset.univ.filter fun g => tetraploidParentCopies g parent = 4

-- The components of the haplotype-dosage QTL model, before their defining clauses are imposed.
structure HaplotypeDosageQTLModel (d : Diallel) where
  f1States : Fin d.parents → Fin d.parents → Finset (Genotype d.parents 4)
  s1States : Fin d.parents → Finset (Genotype d.parents 4)
  haplotypeDose : Fin d.clones → Fin d.loci → Hap d → ℝ
  diplotypeDose : Fin d.clones → Fin d.loci → Dip d → ℝ
  twoLocusDose : Fin d.clones → Fin d.loci → Fin d.loci → Hap d → Hap d → ℝ
  linearPredictor : Finset (Fin d.loci) → Bool → Parameters d → Observation d → ℝ
  additiveIBD : Finset (Fin d.loci) → Matrix (Fin d.clones) (Fin d.clones) ℝ
  dominanceIBD : Finset (Fin d.loci) → Matrix (Fin d.clones) (Fin d.clones) ℝ
  prior : Fin d.loci → Bool → Measure (Parameters d)
  response : Finset (Fin d.loci) → Bool → Parameters d → Measure (Observation d → ℝ)
  score : Fin d.loci → ℝ
  cutoff : ℝ
  selected : Fin d.loci → Prop

/-- **Haplotype-dosage QTL model and IBD relationships for a polyploid diallel.**
For a connected diallel `d`, inheritance posterior `P`, Bayesian specification `b`, responses `y`
and significance level `level ∈ (0, 1)`, this construction packages the existing model components:
haplotype, diplotype and two-locus dosages; the additive/digenic predictor; additive and dominance
IBD relationship matrices; the QTL and GCA-null priors and response laws; and QTL detection by
`DIC(null) - DIC(QTL)` against the stratified-permutation cutoff.

The exact full tetraploid enumerations are included separately from the supplied state supports in
`d`. Each parent contributes a two-multiset of its four labelled homologs, allowing repeated homolog
labels (double reduction): the `10` possible gametes, including the four repeated-homolog gametes,
give `10 * 10 = 100` states for a biparental F1 with distinct parents. A selfed S1 uses every
four-multiset of one parent's four labelled homologs, giving `35` states. These counts are not
asserted for `d.states` or for support-restricted posterior state sets. The F1 field's value when
the two parent arguments coincide is not an F1 enumeration, and no count is asserted for it.

The dosage, predictor, relationship, prior, response, score, cutoff and selection fields are exactly
the helpers already defined in this module. Thus the additive and digenic effects have the supplied
BayesC marginals and zero-sum constraints, and polygenic effects use the chromosome-excluded IBD
relationships. The source gives beta priors to the BayesC mixing probabilities and
inverse-chi-squared priors to their slab variances; it also gives the residual, additive-polygenic
and GCA variances inverse-chi-squared priors. It uses an additive-only scan alternative, averages
relationship matrices over the chromosomes containing no QTL, and permutes phenotypes within each
F1 population. This formulation fixes all hyperparameters and variances, pools the relationship loci
on chromosomes other than the scanned locus, adds digenic dominance effects in the QTL fit, and
carries additive and dominance polygenic effects in both fits. It permutes genotype posteriors while
fixing responses and the observation design. It packages the model definitions and does not restate
`model_identities`.

Source: [R. R. Amadeu, P. R. Muñoz, C. Zheng and J. B. Endelman, *QTL mapping in outbred
tetraploid (and diploid) diallel populations* (Materials and methods, "QTL model", Eqs. (1)–(9),
"Bayesian implementation", "Polygenic effects" and "Model selection")][amadeu2021qtl]. -/
public def_wanted haplotypeDosageQTLModel (d : Diallel) (P : InheritancePosterior d)
    (b : BayesianSpecification d) (y : Observation d → ℝ) (level : ℝ)
    (hlevel : level ∈ Set.Ioo (0 : ℝ) 1) :
    { model : HaplotypeDosageQTLModel d //
      (∀ dam sire,
        model.f1States dam sire = fullTetraploidF1States dam sire ∧
          (dam ≠ sire → (model.f1States dam sire).card = 100)) ∧
      (∀ parent, model.s1States parent = fullTetraploidS1States parent ∧
        (model.s1States parent).card = 35) ∧
      model.haplotypeDose = haplotypeDosage d P ∧
      model.diplotypeDose = diplotypeDosage d P ∧
      model.twoLocusDose = epistasisDosage d P ∧
      model.linearPredictor = predictor d P ∧
      model.additiveIBD = additiveRelationship d P ∧
      model.dominanceIBD = dominanceRelationship d P ∧
      model.prior = (fun j qtl => modelPrior d P b j qtl) ∧
      model.response = responseLaw d P b ∧
      model.score = (fun j => detectionScore d P b j y) ∧
      model.cutoff = permutationThreshold d P b y level ∧
      model.selected = detected d P b y level ∧
      level ∈ Set.Ioo (0 : ℝ) 1 }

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
public theorem_wanted model_identities (d : Diallel) (P : InheritancePosterior d)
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

end WantedExt.Biology.HaplotypeDosageQTLWanted
