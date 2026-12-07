/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Selection
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open scoped BigOperators

namespace WantedExt.Biology.NeutralTransmissionModifierWanted

open MathlibExt.Biology.PopulationGenetics.Selection

/-- Perfect biparental transmission: each parental haplotype is transmitted with probability
one half. -/
noncomputable def perfectTransmission {ι : Type*} [DecidableEq ι] (i j k : ι) : ℝ :=
  ((if i = j then 1 else 0) + (if i = k then 1 else 0)) / 2

/-- A neutral modifier model. `transmission a i j b k` denotes
`T(ai ← aj | bk)`; `recombinedTransmission` uses the same argument order. Viability depends
only on selected haplotypes, so it is independent of modifier alleles. -/
structure NeutralModifierModel (ι μ : Type*) [Fintype ι] where
  biparentalTransmission : ι → ι → ι → ℝ
  biparental_nonneg : ∀ i j k, 0 ≤ biparentalTransmission i j k
  biparental_sum : ∀ j k, ∑ i, biparentalTransmission i j k = 1
  biparental_symm : ∀ i j k, biparentalTransmission i j k = biparentalTransmission i k j
  viability : ι → ι → ℝ
  viability_nonneg : ∀ i j, 0 ≤ viability i j
  viability_symm : ∀ i j, viability i j = viability j i
  recombination : ℝ
  recombination_nonneg : 0 ≤ recombination
  recombination_le_one : recombination ≤ 1
  transmission : μ → ι → ι → μ → ι → ℝ
  recombinedTransmission : μ → ι → ι → μ → ι → ℝ
  transmission_nonneg : ∀ a i j b k, 0 ≤ transmission a i j b k
  recombined_nonneg : ∀ a i j b k, 0 ≤ recombinedTransmission a i j b k
  transmission_sum : ∀ a j b k, ∑ i, transmission a i j b k = 1
  recombined_sum : ∀ a j b k, ∑ i, recombinedTransmission a i j b k = 1
  transmission_phase : ∀ a i j b k, transmission a i j b k = transmission b i j a k
  recombined_phase : ∀ a i j b k,
    recombinedTransmission a i j b k = recombinedTransmission b i j a k

/-- Selected-haplotype frequencies obtained by summing over modifier alleles. -/
def selectedFrequencies {ι μ : Type*} [Fintype μ] (z : μ → ι → ℝ) (i : ι) : ℝ :=
  ∑ b, z b i

/-- Mean fitness, using the existing diploid mean fitness of selected-haplotype frequencies.
Expanding the sums gives `∑ b, ∑ c, ∑ j, ∑ k, w j k * z b j * z c k`. -/
def modifierMeanFitness {ι μ : Type*} [Fintype ι] [Fintype μ]
    (model : NeutralModifierModel ι μ) (z : μ → ι → ℝ) : ℝ :=
  diploidMeanFitness (selectedFrequencies z) model.viability

/-- Marginal fitness from the selection prerequisite. By `marginalFitness_of_symm` and
`model.viability_symm`, this equals `∑ b, ∑ j, z b j * w i j`. -/
noncomputable def modifierMarginalFitness {ι μ : Type*} [Fintype ι] [Fintype μ]
    (model : NeutralModifierModel ι μ) (z : μ → ι → ℝ) (i : ι) : ℝ :=
  marginalFitness (selectedFrequencies z) model.viability i

/-- Random mating, viability selection and transmission for one generation. In the recombination
term the selected parental haplotype positions are exchanged. -/
noncomputable def nextGeneration {ι μ : Type*} [Fintype ι] [Fintype μ]
    (model : NeutralModifierModel ι μ) (z : μ → ι → ℝ) (b : μ) (i : ι) : ℝ :=
  (∑ c, ∑ j, ∑ k, z b j * z c k * model.viability j k *
    ((1 - model.recombination) * model.transmission b i j c k +
      model.recombination * model.recombinedTransmission b i k c j)) /
    modifierMeanFitness model z

/-- A frequency equilibrium with positive marginal fitnesses. Positive mean fitness explicitly
ensures that the recursion's denominator is defined; zero genotype viabilities are permitted. -/
structure ModifierEquilibrium {ι μ : Type*} [Fintype ι] [Fintype μ]
    (model : NeutralModifierModel ι μ) where
  frequencies : μ → ι → ℝ
  frequencies_nonneg : ∀ b i, 0 ≤ frequencies b i
  frequencies_sum : ∑ b, ∑ i, frequencies b i = 1
  equilibrium : ∀ b i, nextGeneration model frequencies b i = frequencies b i
  marginal_pos : ∀ i, 0 < modifierMarginalFitness model frequencies i
  mean_pos : 0 < modifierMeanFitness model frequencies

/-- The positive diagonal matrix `D̂ = diag(ŵ_i / w̄̂)`. -/
noncomputable def fitnessDiagonal {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (model : NeutralModifierModel ι μ) (eq : ModifierEquilibrium model) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i =>
    modifierMarginalFitness model eq.frequencies i / modifierMeanFitness model eq.frequencies

/-- The normalized transmission matrix `Ω_b` for any modifier allele `b`. -/
noncomputable def omega {ι μ : Type*} [Fintype ι] [Fintype μ]
    (model : NeutralModifierModel ι μ) (eq : ModifierEquilibrium model) (b : μ) :
    Matrix ι ι ℝ :=
  fun i j => ∑ c, ∑ k, eq.frequencies c k *
    (model.viability j k / modifierMarginalFitness model eq.frequencies j) *
    ((1 - model.recombination) * model.transmission b i j c k +
      model.recombination * model.recombinedTransmission b i k c j)

/-- The external local stability matrix, its spectral radius, and the selection potential. -/
structure ExternalStabilityData (ι : Type*) where
  matrix : Matrix ι ι ℝ
  radius : ENNReal
  selectionPotential : ℝ

/-- External local stability data for a neutral transmission modifier at a frequency equilibrium.
For every allele `b`, whether present or absent, the matrix is `Ω_b D̂`, its radius is the largest
modulus of all complex eigenvalues, and the selection potential is `max_i ŵ_i / w̄̂ - 1`.
The complex spectrum is taken after mapping the real matrix into the complex numbers.
Finite nonempty index types express the finite collections of haplotypes and modifier alleles;
normalized nonnegative frequencies, `0 ≤ r ≤ 1`, and positive denominators specify the model's
probability domain. The explicit positive mean fitness condition is redundant on this domain
with positive marginal fitnesses and makes division well-defined.

Source: L. Altenberg and M. W. Feldman, "Selection, generalized transmission and the evolution
of modifier genes. I. The reduction principle", Genetics 117 (1987), 559–572,
https://doi.org/10.1093/genetics/117.3.559, pp. 560–563, equations (1), (2), (6), (9), (11),
(13), and (15)–(19). -/
def_wanted externalLocalStability {ι μ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype μ] [Nonempty μ] (model : NeutralModifierModel ι μ)
    (eq : ModifierEquilibrium model) (b : μ) :
    {data : ExternalStabilityData ι //
      data.matrix = omega model eq b * fitnessDiagonal model eq ∧
      data.radius = spectralRadius ℂ (data.matrix.map (algebraMap ℝ ℂ)) ∧
      data.selectionPotential =
        Finset.univ.sup' Finset.univ_nonempty (modifierMarginalFitness model eq.frequencies) /
          modifierMeanFitness model eq.frequencies - 1}

end WantedExt.Biology.NeutralTransmissionModifierWanted
