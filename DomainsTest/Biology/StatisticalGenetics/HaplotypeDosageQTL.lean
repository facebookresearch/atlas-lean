/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.HaplotypeDosageQTL
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for the haplotype-dosage QTL identities

A two-parent tetraploid cross has two clones, two chromosomes, and one observation
per clone. The singleton fixture contains two copies of homolog 0 of each parent,
`(0, 0)` and `(1, 0)`. The mixed fixture adds a genotype containing homologs 0 and 1
of each parent and assigns different posterior weights to the two clones.
The examples exercise dosage multiplicities and totals, label probabilities, independent
matching, epistasis, combining abilities, both Gaussian fits and covariance blocks,
chromosome exclusion, positive semidefiniteness, and the strict detection threshold.

The concrete model is `DomainsTest.Biology.StatisticalGenetics.HaplotypeDosageQTL.tetraploid`, with
`DomainsTest.Biology.StatisticalGenetics.HaplotypeDosageQTL.repeatedGenotype` and
`DomainsTest.Biology.StatisticalGenetics.HaplotypeDosageQTL.pointPosterior`. Its entries are computed by
`DomainsTest.Biology.StatisticalGenetics.HaplotypeDosageQTL.haplotype_dose`,
`DomainsTest.Biology.StatisticalGenetics.HaplotypeDosageQTL.diplotype_dose`,
`DomainsTest.Biology.StatisticalGenetics.HaplotypeDosageQTL.additive_entry`, and
`DomainsTest.Biology.StatisticalGenetics.HaplotypeDosageQTL.dominance_entry`.

`DomainsTest.Biology.StatisticalGenetics.HaplotypeDosageQTL.mixedTetraploid` adds
`DomainsTest.Biology.StatisticalGenetics.HaplotypeDosageQTL.mixedGenotype`.
`DomainsTest.Biology.StatisticalGenetics.HaplotypeDosageQTL.mixedPosterior` uses
`DomainsTest.Biology.StatisticalGenetics.HaplotypeDosageQTL.repeatedWeight` to give the
singleton genotype probabilities 1/2 and 1/4 at the two clones. Its dosage and relationship
entries are computed by
`DomainsTest.Biology.StatisticalGenetics.HaplotypeDosageQTL.mixed_haplotype_dose`,
`DomainsTest.Biology.StatisticalGenetics.HaplotypeDosageQTL.mixed_diplotype_dose`,
`DomainsTest.Biology.StatisticalGenetics.HaplotypeDosageQTL.mixed_additive_entry`, and
`DomainsTest.Biology.StatisticalGenetics.HaplotypeDosageQTL.mixed_dominance_entry`.
`DomainsTest.Biology.StatisticalGenetics.HaplotypeDosageQTL.cloneSwap` changes these posteriors.
-/

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.HaplotypeDosageQTLWanted
open scoped BigOperators ENNReal

namespace DomainsTest.Biology.StatisticalGenetics.HaplotypeDosageQTL

private def repeatedGenotype : Genotype 2 4 :=
  ⟨{(0, 0), (0, 0), (1, 0), (1, 0)}, by decide⟩

private abbrev tetraploid : Diallel where
  parents := 2
  ploidy := 4
  clones := 2
  loci := 2
  populations := 1
  replicates := fun _ => 1
  covariates := 0
  chromosomes := 2
  parents_pos := by decide
  ploidy_two := by decide
  ploidy_even := by decide
  clones_pos := by decide
  population := fun _ => 0
  population_surjective := fun q => ⟨0, Subsingleton.elim _ _⟩
  dam := fun _ => 0
  sire := fun _ => 1
  crossingGraph := ⊤
  crossing_edges := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp
  connected := SimpleGraph.connected_top
  states := fun _ _ => {repeatedGenotype}
  states_nonempty := fun _ _ => Finset.singleton_nonempty _
  inherited := by
    intro q j g hg k hk
    simp only [Finset.mem_singleton] at hg
    subst g
    simp only [repeatedGenotype, Fin.isValue, Multiset.insert_eq_cons, Sym.coe_mk,
      Multiset.mem_cons, Multiset.mem_singleton, or_self, or_self_left] at hk
    rcases hk with rfl | rfl <;> simp
  f1_balanced := by
    intro q j g hg hne
    simp only [Finset.mem_singleton] at hg
    subst g
    decide
  chromosome := id
  qtl := ∅
  scan := Finset.univ
  scan_nonempty := Finset.univ_nonempty
  relationshipLoci := Finset.univ
  outside_nonempty := by
    intro j hj
    fin_cases j <;> decide
  covariate := fun _ r => r.elim0

open scoped Classical in
private noncomputable def pointPosterior : InheritancePosterior tetraploid where
  probability := fun _ _ g => if g = repeatedGenotype then 1 else 0
  nonneg := by intro i j g; split_ifs <;> norm_num
  supported := by
    intro i j g hg
    exact ite_eq_right (fun h => hg (Finset.mem_singleton.mpr h))
  normalized := by intro i j; simp [tetraploid]

private theorem haplotype_dose (i j : Fin 2) (k : Haplotype 2 4) :
    haplotypeDosage tetraploid pointPosterior i j k =
      haplotypeMultiplicity tetraploid repeatedGenotype k := by
  classical
  unfold haplotypeDosage
  change (∑ g ∈ ({repeatedGenotype} : Finset (Genotype 2 4)),
    (haplotypeMultiplicity tetraploid g k : ℝ) * pointPosterior.probability i j g) = _
  rw [Finset.sum_singleton]
  simp [pointPosterior]

private theorem diplotype_dose (i j : Fin 2) (k : Diplotype 2 4) :
    diplotypeDosage tetraploid pointPosterior i j k =
      diplotypeMultiplicity tetraploid repeatedGenotype k := by
  classical
  unfold diplotypeDosage
  change (∑ g ∈ ({repeatedGenotype} : Finset (Genotype 2 4)),
    (diplotypeMultiplicity tetraploid g k : ℝ) * pointPosterior.probability i j g) = _
  rw [Finset.sum_singleton]
  simp [pointPosterior]

example : haplotypeDosage tetraploid pointPosterior 0 0 (0, 0) = 2 ∧
    diplotypeDosage tetraploid pointPosterior 0 0 s((0, 0), (0, 0)) = 1 ∧
    diplotypeDosage tetraploid pointPosterior 0 0 s((0, 0), (1, 0)) = 4 := by
  rw [haplotype_dose, diplotype_dose, diplotype_dose]
  exact_mod_cast (by decide :
    haplotypeMultiplicity tetraploid repeatedGenotype (0, 0) = 2 ∧
    diplotypeMultiplicity tetraploid repeatedGenotype s((0, 0), (0, 0)) = 1 ∧
    diplotypeMultiplicity tetraploid repeatedGenotype s((0, 0), (1, 0)) = 4)

example (b : BayesianSpecification tetraploid) (y : Observation tetraploid → ℝ)
    (hfit : FitRegularity tetraploid pointPosterior b y) :
    (∑ k, haplotypeDosage tetraploid pointPosterior 0 0 k) = 4 ∧
      (∑ k, diplotypeDosage tetraploid pointPosterior 0 0 k) = 6 := by
  exact (model_identities tetraploid pointPosterior b y (1 / 20)
    (by norm_num) hfit).1 0 0

example (b : BayesianSpecification tetraploid) (y : Observation tetraploid → ℝ)
    (hfit : FitRegularity tetraploid pointPosterior b y) :
    (homologLabelLaw tetraploid pointPosterior 0 0 (0, 0)).toReal = 1 / 2 ∧
      (diplotypeLabelLaw tetraploid pointPosterior 0 0 s((0, 0), (0, 0))).toReal = 1 / 6 ∧
      (diplotypeLabelLaw tetraploid pointPosterior 0 0 s((0, 0), (1, 0))).toReal = 2 / 3 := by
  have h := (model_identities tetraploid pointPosterior b y (1 / 20)
    (by norm_num) hfit).2.1 0 0
  rw [h.1, h.2, h.2, haplotype_dose, diplotype_dose, diplotype_dose]
  have h₁ : haplotypeMultiplicity tetraploid repeatedGenotype (0, 0) = 2 := by decide
  have h₂ : diplotypeMultiplicity tetraploid repeatedGenotype s((0, 0), (0, 0)) = 1 := by decide
  have h₃ : diplotypeMultiplicity tetraploid repeatedGenotype s((0, 0), (1, 0)) = 4 := by decide
  norm_num [h₁, h₂, h₃, tetraploid, Nat.choose]

example (b : BayesianSpecification tetraploid) (y : Observation tetraploid → ℝ)
    (hfit : FitRegularity tetraploid pointPosterior b y) :
    epistasisDosage tetraploid pointPosterior 0 0 1 (0, 0) (0, 0) = 4 ∧
      epistasisDosage tetraploid pointPosterior 0 0 0 (0, 0) (0, 0) = 4 := by
  have h := (model_identities tetraploid pointPosterior b y (1 / 20)
    (by norm_num) hfit).2.2.1
  rw [h, h]
  simp only [haplotype_dose]
  have hc : haplotypeMultiplicity tetraploid repeatedGenotype (0, 0) = 2 := by decide
  norm_num [hc]

example (b : BayesianSpecification tetraploid) (y : Observation tetraploid → ℝ)
    (hfit : FitRegularity tetraploid pointPosterior b y) :
    expectedCrossAdditive tetraploid (fun _ k => (k.1 : ℝ) + k.2) 0 0 = 8 := by
  have h := (model_identities tetraploid pointPosterior b y (1 / 20)
    (by norm_num) hfit).2.2.2.1
  rw [h]
  norm_num [generalCombiningAbility, tetraploid, Fin.sum_univ_succ]

example : outsideChromosome tetraploid 0 = {1} ∧
    outsideChromosome tetraploid 1 = {0} := by
  decide

private theorem additive_entry (i i' : Fin 2) (j : Fin 2) :
    additiveRelationship tetraploid pointPosterior {j} i i' = 2 := by
  classical
  unfold additiveRelationship relationship
  simp only [Finset.sum_singleton, Finset.card_singleton, haplotype_dose]
  simp only [Nat.cast_ofNat, Nat.cast_one, mul_one]
  change (∑ k : Fin 2 × Fin 4,
    (haplotypeMultiplicity tetraploid repeatedGenotype k : ℝ) *
      haplotypeMultiplicity tetraploid repeatedGenotype k) / 4 = 2
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, haplotypeMultiplicity,
    repeatedGenotype, Multiset.insert_eq_cons]

private theorem dominance_entry (i i' : Fin 2) (j : Fin 2) :
    dominanceRelationship tetraploid pointPosterior {j} i i' = 3 := by
  classical
  unfold dominanceRelationship relationship
  simp only [Finset.sum_singleton, Finset.card_singleton, diplotype_dose]
  have hsum : (∑ k : Diplotype 2 4,
      diplotypeMultiplicity tetraploid repeatedGenotype k ^ 2) = 18 := by decide
  have hsum' : (∑ k : Diplotype 2 4,
      (diplotypeMultiplicity tetraploid repeatedGenotype k : ℝ) ^ 2) = 18 := by
    exact_mod_cast hsum
  simp only [← pow_two]
  norm_num only [Nat.choose, Nat.cast_ofNat, Nat.cast_one, mul_one]
  change (∑ k : Diplotype 2 4,
    (diplotypeMultiplicity tetraploid repeatedGenotype k : ℝ) ^ 2) / 6 = 3
  rw [hsum']
  norm_num

example (b : BayesianSpecification tetraploid) (y : Observation tetraploid → ℝ)
    (hfit : FitRegularity tetraploid pointPosterior b y) :
    matchingProbability (homologLabelLaw tetraploid pointPosterior) {0} 0 0 = 1 / 2 ∧
      matchingProbability (diplotypeLabelLaw tetraploid pointPosterior) {0} 0 1 = 1 / 2 := by
  have h := (model_identities tetraploid pointPosterior b y (1 / 20)
    (by norm_num) hfit).2.2.2.2.1 {0} (Finset.singleton_nonempty _)
  have hA := (h.2.2 0 0).1
  have hD := (h.2.2 0 1).2
  rw [additive_entry] at hA
  rw [dominance_entry] at hD
  change 2 = 4 * _ at hA
  change 3 = 6 * _ at hD
  constructor <;> linarith

example (b : BayesianSpecification tetraploid) (y : Observation tetraploid → ℝ)
    (hfit : FitRegularity tetraploid pointPosterior b y) :
    covariance (fun u => u.ofLp (false, 0)) (fun u => u.ofLp (false, 1))
        (polygenicLaw tetraploid pointPosterior b 0) = 2 * (b.additiveVariance : ℝ) ∧
      covariance (fun u => u.ofLp (true, 0)) (fun u => u.ofLp (true, 1))
        (polygenicLaw tetraploid pointPosterior b 0) = 3 * (b.dominanceVariance : ℝ) ∧
      covariance (fun u => u.ofLp (false, 0)) (fun u => u.ofLp (true, 0))
        (polygenicLaw tetraploid pointPosterior b 0) = 0 := by
  have h := ((model_identities tetraploid pointPosterior b y (1 / 20)
    (by norm_num) hfit).2.2.2.2.2.1 0 (Finset.mem_univ _)).2
  rw [h, h, h]
  have hout : outsideChromosome tetraploid 0 = {1} := by decide
  have hA : additiveRelationship tetraploid pointPosterior {1} 0 1 = 2 := additive_entry 0 1 1
  have hD : dominanceRelationship tetraploid pointPosterior {1} 0 1 = 3 := dominance_entry 0 1 1
  simp [polygenicCovariance, hout, hA, hD, mul_comm]

example (b : BayesianSpecification tetraploid) (y : Observation tetraploid → ℝ)
    (hfit : FitRegularity tetraploid pointPosterior b y) (θ : Parameters tetraploid) :
    responseLaw tetraploid pointPosterior b {0, 1} false θ =
        volume.withDensity (fun z => ENNReal.ofReal
          (likelihood tetraploid pointPosterior b {0, 1} false z θ)) ∧
      responseLaw tetraploid pointPosterior b {0, 1} true θ =
        volume.withDensity (fun z => ENNReal.ofReal
          (likelihood tetraploid pointPosterior b {0, 1} true z θ)) := by
  have h := (model_identities tetraploid pointPosterior b y (1 / 20)
    (by norm_num) hfit).2.2.2.2.2.2.1
  exact ⟨h _ false θ, h _ true θ⟩

example (b : BayesianSpecification tetraploid) (y : Observation tetraploid → ℝ)
    (hfit : FitRegularity tetraploid pointPosterior b y) (j : Fin 2)
    (hboundary : dic tetraploid pointPosterior b j false y -
      dic tetraploid pointPosterior b j true y =
        permutationThreshold tetraploid pointPosterior b y (1 / 20)) :
    ¬ detected tetraploid pointPosterior b y (1 / 20) j := by
  have h := (model_identities tetraploid pointPosterior b y (1 / 20)
    (by norm_num) hfit).2.2.2.2.2.2.2.2 j
  rw [h, hboundary]
  simp

example (b : BayesianSpecification tetraploid) (y : Observation tetraploid → ℝ)
    (hfit : FitRegularity tetraploid pointPosterior b y) :
    (19 : ℝ) / 20 ≤ permutationCDF tetraploid pointPosterior b y
      (permutationThreshold tetraploid pointPosterior b y (1 / 20)) := by
  have h := (model_identities tetraploid pointPosterior b y (1 / 20)
    (by norm_num) hfit).2.2.2.2.2.2.2.1
  convert h using 1; norm_num

example (b : BayesianSpecification tetraploid) (y : Observation tetraploid → ℝ)
    (hfit : FitRegularity tetraploid pointPosterior b y) :
    (additiveRelationship tetraploid pointPosterior Finset.univ).PosSemidef ∧
      (dominanceRelationship tetraploid pointPosterior Finset.univ).PosSemidef ∧
      (polygenicCovariance tetraploid pointPosterior b 0).PosSemidef ∧
      (polygenicCovariance tetraploid pointPosterior b 1).PosSemidef := by
  have h := model_identities tetraploid pointPosterior b y (1 / 20) (by norm_num) hfit
  have hR := h.2.2.2.2.1 Finset.univ Finset.univ_nonempty
  have hC := h.2.2.2.2.2.1
  exact ⟨hR.1, hR.2.1, (hC 0 (Finset.mem_univ _)).1, (hC 1 (Finset.mem_univ _)).1⟩

private def mixedGenotype : Genotype 2 4 :=
  ⟨{(0, 0), (0, 1), (1, 0), (1, 1)}, by decide⟩

private abbrev mixedTetraploid : Diallel :=
  { tetraploid with
    states := fun _ _ => {repeatedGenotype, mixedGenotype}
    states_nonempty := fun _ _ => ⟨repeatedGenotype, by simp⟩
    inherited := by
      intro q j g hg k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact tetraploid.inherited q j repeatedGenotype (by simp [tetraploid]) k hk
      · simp only [mixedGenotype, Fin.isValue, Multiset.insert_eq_cons, Sym.coe_mk,
          Multiset.mem_cons, Multiset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> simp [tetraploid]
    f1_balanced := by
      intro q j g hg hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · change (repeatedGenotype.toMultiset.filter (fun k => k.1 = 0)).card = 2
        decide
      · change (mixedGenotype.toMultiset.filter (fun k => k.1 = 0)).card = 2
        decide }

private noncomputable def repeatedWeight (i : Fin 2) : ℝ := if i = 0 then 1 / 2 else 1 / 4

open scoped Classical in
private noncomputable def mixedPosterior : InheritancePosterior mixedTetraploid where
  probability := fun i _ g => if g = repeatedGenotype then repeatedWeight i
    else if g = mixedGenotype then 1 - repeatedWeight i else 0
  nonneg := by
    intro i j g
    fin_cases i <;> simp only [repeatedWeight] <;> split_ifs <;> norm_num
  supported := by
    intro i j g hg
    have h₁ : g ≠ repeatedGenotype := fun h => hg (by simp [mixedTetraploid, h])
    have h₂ : g ≠ mixedGenotype := fun h => hg (by simp [mixedTetraploid, h])
    simp [h₁, h₂]
  normalized := by
    intro i j
    have hne : repeatedGenotype ≠ mixedGenotype := by decide
    simp [mixedTetraploid, hne, Ne.symm hne]

private theorem mixed_haplotype_dose (i j : Fin 2) (k : Haplotype 2 4) :
    haplotypeDosage mixedTetraploid mixedPosterior i j k =
      haplotypeMultiplicity mixedTetraploid repeatedGenotype k * repeatedWeight i +
      haplotypeMultiplicity mixedTetraploid mixedGenotype k * (1 - repeatedWeight i) := by
  classical
  have hne : repeatedGenotype ≠ mixedGenotype := by decide
  simp [haplotypeDosage, mixedTetraploid, mixedPosterior, hne, Ne.symm hne]

private theorem mixed_diplotype_dose (i j : Fin 2) (k : Diplotype 2 4) :
    diplotypeDosage mixedTetraploid mixedPosterior i j k =
      diplotypeMultiplicity mixedTetraploid repeatedGenotype k * repeatedWeight i +
      diplotypeMultiplicity mixedTetraploid mixedGenotype k * (1 - repeatedWeight i) := by
  classical
  have hne : repeatedGenotype ≠ mixedGenotype := by decide
  simp [diplotypeDosage, mixedTetraploid, mixedPosterior, hne, Ne.symm hne]

example : haplotypeDosage mixedTetraploid mixedPosterior 0 0 (0, 0) = 3 / 2 ∧
    haplotypeDosage mixedTetraploid mixedPosterior 1 0 (0, 0) = 5 / 4 ∧
    diplotypeDosage mixedTetraploid mixedPosterior 0 0 s((0, 0), (0, 0)) = 1 / 2 := by
  rw [mixed_haplotype_dose, mixed_haplotype_dose, mixed_diplotype_dose]
  have h₁ : haplotypeMultiplicity mixedTetraploid repeatedGenotype (0, 0) = 2 := by decide
  have h₂ : haplotypeMultiplicity mixedTetraploid mixedGenotype (0, 0) = 1 := by decide
  have h₃ : diplotypeMultiplicity mixedTetraploid repeatedGenotype s((0, 0), (0, 0)) = 1 :=
    by decide
  have h₄ : diplotypeMultiplicity mixedTetraploid mixedGenotype s((0, 0), (0, 0)) = 0 :=
    by decide
  norm_num [h₁, h₂, h₃, h₄, repeatedWeight]

example (b : BayesianSpecification mixedTetraploid) (y : Observation mixedTetraploid → ℝ)
    (hfit : FitRegularity mixedTetraploid mixedPosterior b y) :
    (∑ k, haplotypeDosage mixedTetraploid mixedPosterior 0 0 k) = 4 ∧
      (∑ k, diplotypeDosage mixedTetraploid mixedPosterior 1 0 k) = 6 := by
  have h := (model_identities mixedTetraploid mixedPosterior b y (1 / 20)
    (by norm_num) hfit).1
  exact ⟨(h 0 0).1, (h 1 0).2⟩

example (b : BayesianSpecification mixedTetraploid) (y : Observation mixedTetraploid → ℝ)
    (hfit : FitRegularity mixedTetraploid mixedPosterior b y) :
    (homologLabelLaw mixedTetraploid mixedPosterior 0 0 (0, 0)).toReal = 3 / 8 ∧
      (diplotypeLabelLaw mixedTetraploid mixedPosterior 0 0 s((0, 0), (0, 0))).toReal =
        1 / 12 := by
  have h := (model_identities mixedTetraploid mixedPosterior b y (1 / 20)
    (by norm_num) hfit).2.1 0 0
  rw [h.1, h.2, mixed_haplotype_dose, mixed_diplotype_dose]
  have h₁ : haplotypeMultiplicity mixedTetraploid repeatedGenotype (0, 0) = 2 := by decide
  have h₂ : haplotypeMultiplicity mixedTetraploid mixedGenotype (0, 0) = 1 := by decide
  have h₃ : diplotypeMultiplicity mixedTetraploid repeatedGenotype s((0, 0), (0, 0)) = 1 :=
    by decide
  have h₄ : diplotypeMultiplicity mixedTetraploid mixedGenotype s((0, 0), (0, 0)) = 0 :=
    by decide
  norm_num [h₁, h₂, h₃, h₄, repeatedWeight, mixedTetraploid, tetraploid, Nat.choose]

example (b : BayesianSpecification mixedTetraploid) (y : Observation mixedTetraploid → ℝ)
    (hfit : FitRegularity mixedTetraploid mixedPosterior b y) :
    epistasisDosage mixedTetraploid mixedPosterior 0 0 1 (0, 0) (0, 0) = 9 / 4 := by
  have h := (model_identities mixedTetraploid mixedPosterior b y (1 / 20)
    (by norm_num) hfit).2.2.1
  rw [h, mixed_haplotype_dose, mixed_haplotype_dose]
  have h₁ : haplotypeMultiplicity mixedTetraploid repeatedGenotype (0, 0) = 2 := by decide
  have h₂ : haplotypeMultiplicity mixedTetraploid mixedGenotype (0, 0) = 1 := by decide
  norm_num [h₁, h₂, repeatedWeight]

private theorem mixed_additive_entry (i i' : Fin 2) (j : Fin 2) :
    additiveRelationship mixedTetraploid mixedPosterior {j} i i' =
      1 + repeatedWeight i * repeatedWeight i' := by
  classical
  unfold additiveRelationship relationship
  simp only [Finset.sum_singleton, Finset.card_singleton, mixed_haplotype_dose]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, haplotypeMultiplicity,
    repeatedGenotype, mixedGenotype, mixedTetraploid, tetraploid, Multiset.insert_eq_cons]
  ring

private theorem mixed_dominance_entry (i i' : Fin 2) (j : Fin 2) :
    dominanceRelationship mixedTetraploid mixedPosterior {j} i i' =
      (6 - 2 * repeatedWeight i - 2 * repeatedWeight i' +
        16 * repeatedWeight i * repeatedWeight i') / 6 := by
  classical
  let r := fun k : Diplotype 2 4 => diplotypeMultiplicity mixedTetraploid repeatedGenotype k
  let s := fun k : Diplotype 2 4 => diplotypeMultiplicity mixedTetraploid mixedGenotype k
  have hr : (∑ k, r k * r k) = 18 := by decide
  have hrs : (∑ k, r k * s k) = 4 := by decide
  have hs : (∑ k, s k * s k) = 6 := by decide
  have hr' : (∑ k, (r k : ℝ) * r k) = 18 := by exact_mod_cast hr
  have hrs' : (∑ k, (r k : ℝ) * s k) = 4 := by exact_mod_cast hrs
  have hs' : (∑ k, (s k : ℝ) * s k) = 6 := by exact_mod_cast hs
  unfold dominanceRelationship relationship
  simp only [Finset.sum_singleton, Finset.card_singleton, mixed_diplotype_dose]
  norm_num only [Nat.choose, Nat.cast_ofNat, Nat.cast_one, mul_one]
  change (∑ k, ((r k : ℝ) * repeatedWeight i + s k * (1 - repeatedWeight i)) *
    (r k * repeatedWeight i' + s k * (1 - repeatedWeight i'))) / 6 = _
  have he (k : Diplotype 2 4) :
      ((r k : ℝ) * repeatedWeight i + s k * (1 - repeatedWeight i)) *
        (r k * repeatedWeight i' + s k * (1 - repeatedWeight i')) =
      repeatedWeight i * repeatedWeight i' * ((r k : ℝ) * r k) +
        (repeatedWeight i * (1 - repeatedWeight i') +
          (1 - repeatedWeight i) * repeatedWeight i') * ((r k : ℝ) * s k) +
        (1 - repeatedWeight i) * (1 - repeatedWeight i') * ((s k : ℝ) * s k) := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, hr', hrs', hs']
  ring

example : additiveRelationship mixedTetraploid mixedPosterior {0} 0 0 = 5 / 4 ∧
    additiveRelationship mixedTetraploid mixedPosterior {0} 0 1 = 9 / 8 ∧
    dominanceRelationship mixedTetraploid mixedPosterior {0} 0 0 = 4 / 3 ∧
    dominanceRelationship mixedTetraploid mixedPosterior {0} 0 1 = 13 / 12 := by
  rw [mixed_additive_entry, mixed_additive_entry, mixed_dominance_entry, mixed_dominance_entry]
  norm_num [repeatedWeight]

example (b : BayesianSpecification mixedTetraploid) (y : Observation mixedTetraploid → ℝ)
    (hfit : FitRegularity mixedTetraploid mixedPosterior b y) :
    matchingProbability (homologLabelLaw mixedTetraploid mixedPosterior) {0} 0 1 = 9 / 32 ∧
      matchingProbability (diplotypeLabelLaw mixedTetraploid mixedPosterior) {0} 0 1 =
        13 / 72 := by
  have h := (model_identities mixedTetraploid mixedPosterior b y (1 / 20)
    (by norm_num) hfit).2.2.2.2.1 {0} (Finset.singleton_nonempty _)
  have hA := (h.2.2 0 1).1
  have hD := (h.2.2 0 1).2
  rw [mixed_additive_entry] at hA
  rw [mixed_dominance_entry] at hD
  norm_num [repeatedWeight, mixedTetraploid, tetraploid, Nat.choose] at hA hD
  constructor <;> linarith

private def cloneSwap : StratifiedPermutation mixedTetraploid :=
  ⟨Equiv.swap 0 1, fun _ => rfl⟩

example : (permutedPosterior mixedTetraploid mixedPosterior cloneSwap).probability
      0 0 repeatedGenotype = 1 / 4 ∧
    mixedPosterior.probability 0 0 repeatedGenotype = 1 / 2 := by
  norm_num [permutedPosterior, cloneSwap, mixedPosterior, repeatedWeight]

example (b : BayesianSpecification mixedTetraploid) (y : Observation mixedTetraploid → ℝ)
    (hfit : FitRegularity mixedTetraploid mixedPosterior b y) :
    (19 : ℝ) / 20 ≤ permutationCDF mixedTetraploid mixedPosterior b y
      (permutationThreshold mixedTetraploid mixedPosterior b y (1 / 20)) := by
  have h := (model_identities mixedTetraploid mixedPosterior b y (1 / 20)
    (by norm_num) hfit).2.2.2.2.2.2.2.1
  convert h using 1; norm_num

example (b : BayesianSpecification mixedTetraploid) (y : Observation mixedTetraploid → ℝ)
    (hfit : FitRegularity mixedTetraploid mixedPosterior b y) (j : Fin 2)
    (habove : permutationThreshold mixedTetraploid mixedPosterior b y (1 / 20) <
      dic mixedTetraploid mixedPosterior b j false y -
        dic mixedTetraploid mixedPosterior b j true y) :
    detected mixedTetraploid mixedPosterior b y (1 / 20) j := by
  have h := (model_identities mixedTetraploid mixedPosterior b y (1 / 20)
    (by norm_num) hfit).2.2.2.2.2.2.2.2 j
  exact h.mpr ⟨Finset.mem_univ _, habove⟩

end DomainsTest.Biology.StatisticalGenetics.HaplotypeDosageQTL
