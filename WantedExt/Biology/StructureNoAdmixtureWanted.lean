/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import MathlibExt.Probability.Distributions.Dirichlet
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Invariance

/-!
# STRUCTURE without admixture

The diploid observation model, its independent priors, and its two Gibbs block updates.
-/

@[expose] public section

namespace WantedExt.Biology.StructureNoAdmixtureWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open scoped ENNReal BigOperators

abbrev Labels (N K : ℕ) := Fin N → Fin (K + 1)

abbrev Frequencies (K L : ℕ) (J : Fin L → ℕ) :=
  (t : Fin (K + 1) × Fin L) → Fin (J t.2 + 1) → ℝ

abbrev Observations (N L : ℕ) (J : Fin L → ℕ) :=
  (t : Fin N × Fin L) → Fin (J t.2 + 1) × Fin (J t.2 + 1)

/-- Each population–locus vector belongs to the closed simplex. -/
def IsSimplex {K L : ℕ} {J : Fin L → ℕ} (p : Frequencies K L J) : Prop :=
  (∀ t j, 0 ≤ p t j) ∧ (∀ t, ∑ j, p t j = 1)

/-- The law on alleles that gives allele $j$ probability $p_j$, for a vector $p$ in the simplex. -/
noncomputable def alleleLaw {n : ℕ} (p : Fin (n + 1) → ℝ)
    (hpos : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun j => ENNReal.ofReal (p j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hpos j), hsum]
    simp)

/-- Independent ordered genotypes at every individual–locus pair, using the existing
Hardy–Weinberg offspring construction. Both copies use the individual's single label. -/
noncomputable def observationLaw {N K L : ℕ} {J : Fin L → ℕ}
    (z : Labels N K) (p : Frequencies K L J) (hp : IsSimplex p) :
    Measure (Observations N L J) :=
  Measure.pi fun t : Fin N × Fin L =>
    (offspring (iidGenotype (alleleLaw (p (z t.1, t.2))
      (hp.1 (z t.1, t.2)) (hp.2 (z t.1, t.2))))).toMeasure

/-- Independent uniform population labels. -/
noncomputable def labelPrior (N K : ℕ) : Measure (Labels N K) :=
  Measure.pi fun _ : Fin N => (PMF.uniformFintype (Fin (K + 1))).toMeasure

/-- Independent Dirichlet frequency vectors over population–locus pairs. -/
noncomputable def frequencyPrior {K L : ℕ} {J : Fin L → ℕ}
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) : Measure (Frequencies K L J) :=
  Measure.pi fun t : Fin (K + 1) × Fin L => dirichletMeasure (α t.2)

/-- The prior: the product of the label prior and the frequency prior. -/
noncomputable def prior (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) :
    Measure (Labels N K × Frequencies K L J) :=
  (labelPrior N K).prod (frequencyPrior α)

/-- The likelihood of both allele copies of individual $i$ in population $k$:
$\prod_l p_{k,l}(a_{il})\, p_{k,l}(b_{il})$, where $(a_{il}, b_{il})$ is the individual's ordered
genotype at locus $l$ and each frequency is read through `ENNReal.ofReal`. -/
noncomputable def labelWeight {N K L : ℕ} {J : Fin L → ℕ}
    (x : Observations N L J) (p : Frequencies K L J) (i : Fin N) (k : Fin (K + 1)) :
    ℝ≥0∞ :=
  ∏ l, ENNReal.ofReal (p (k, l) (x (i, l)).1) *
    ENNReal.ofReal (p (k, l) (x (i, l)).2)

/-- The likelihood of the observations given labels $z$ and frequencies $p$: the product over
individuals $i$ of the likelihood of individual $i$ in population $z_i$, extended off the simplex
by `ENNReal.ofReal`. -/
noncomputable def likelihood {N K L : ℕ} {J : Fin L → ℕ}
    (x : Observations N L J) (s : Labels N K × Frequencies K L J) : ℝ≥0∞ :=
  ∏ i, labelWeight x s.2 i (s.1 i)

/-- The joint law of labels, frequencies and observations: labels and frequencies follow the
prior, and given them the observation $x$ has probability equal to the likelihood of $x$. -/
noncomputable def modelLaw {N K L : ℕ} {J : Fin L → ℕ}
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) :
    Measure ((Labels N K × Frequencies K L J) × Observations N L J) :=
  Measure.sum fun x : Observations N L J =>
    ((prior N K L J α).withDensity (likelihood x)).map (fun s => (s, x))

/-- The posterior given observations $x$: the prior weighted by the likelihood of $x$, normalized
by `cond` to total mass one. -/
noncomputable def posterior {N K L : ℕ} {J : Fin L → ℕ}
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (x : Observations N L J) :
    Measure (Labels N K × Frequencies K L J) :=
  cond ((prior N K L J α).withDensity (likelihood x)) Set.univ

/-- Count allele copies, including both copies of a homozygote. -/
noncomputable def alleleCount {N K L : ℕ} {J : Fin L → ℕ}
    (x : Observations N L J) (z : Labels N K) (k : Fin (K + 1))
    (l : Fin L) (j : Fin (J l + 1)) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin N × Fin 2 =>
    z t.1 = k ∧ (if t.2 = 0 then (x (t.1, l)).1 else (x (t.1, l)).2) = j).card

/-- Given observations $x$ and labels $z$, independently for each population $k$ and locus $l$, the
Dirichlet law with parameters $\alpha_{l,j} + n_{klj}$, where $n_{klj}$ counts the copies of allele
$j$ at locus $l$ among individuals with label $k$. -/
noncomputable def frequencyDraw {N K L : ℕ} {J : Fin L → ℕ}
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (x : Observations N L J)
    (z : Labels N K) : Measure (Frequencies K L J) :=
  Measure.pi fun t : Fin (K + 1) × Fin L =>
    dirichletMeasure (fun j => α t.2 j + alleleCount x z t.1 t.2 j)

/-- The normalized population weights for one individual. At zero evidence use the
uniform prior, providing a probability measure even away from posterior support. -/
noncomputable def individualLabelDraw {N K L : ℕ} {J : Fin L → ℕ}
    (x : Observations N L J) (p : Frequencies K L J) (i : Fin N) :
    Measure (Fin (K + 1)) := by
  classical
  exact if (∑ k, labelWeight x p i k) = 0 then
    (PMF.uniformFintype (Fin (K + 1))).toMeasure
  else Measure.sum fun k : Fin (K + 1) =>
    (labelWeight x p i k / ∑ k', labelWeight x p i k') • Measure.dirac k

/-- The label block draw given observations and frequencies: the labels of the individuals are
independent, each drawn from its individual label draw. -/
noncomputable def labelDraw {N K L : ℕ} {J : Fin L → ℕ}
    (x : Observations N L J) (p : Frequencies K L J) : Measure (Labels N K) :=
  Measure.pi fun i : Fin N => individualLabelDraw x p i

/-- **STRUCTURE's no-admixture model and Gibbs sampler.** There are `N` diploid
individuals and `L` unlinked loci, `K + 1` populations, and `J l + 1` alleles at
locus `l`. Successor indexing represents every positive population and allele count;
`N` and `L` may be zero. Observations are ordered pairs of allele copies. One label
per individual is shared by both copies at every locus.

The product observation law gives conditional independence of all copies, with
Hardy–Weinberg proportions and linkage equilibrium. The product prior gives
independent uniform labels, independent positive-parameter Dirichlet vectors, and
independence of these two blocks. Bayes' posterior has the two stated independent
full conditionals: Dirichlet parameters add counts of both copies, and label masses
are normalized products of the corresponding allele frequencies. The frequency
conditional uses normalized finite-event conditioning; the label conditional is
specified by disintegration over the frequency marginal. Zero-evidence label states
use an arbitrary uniform extension; the posterior has positive evidence almost
everywhere. Both Markov block updates, and a frequency-then-label sweep, preserve
the posterior.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population
structure using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945. -/
theorem_wanted structure_no_admixture_gibbs (N K L : ℕ) (J : Fin L → ℕ)
    (α : (l : Fin L) → Fin (J l + 1) → ℝ) (hα : ∀ l j, 0 < α l j)
    (x : Observations N L J) :
    (∀ (z : Labels N K) (p : Frequencies K L J) (hp : IsSimplex p),
      observationLaw z p hp {x} = likelihood x (z, p) ∧
      ∀ (i : Fin N) (l : Fin L) (a : Fin 2) (j : Fin (J l + 1)),
        (observationLaw z p hp)
          {y | (if a = 0 then (y (i, l)).1 else (y (i, l)).2) = j} =
            ENNReal.ofReal (p (z i, l) j)) ∧
    IsProbabilityMeasure (prior N K L J α) ∧
    (∀ᵐ s ∂prior N K L J α, IsSimplex s.2) ∧
    (∀ (i : Fin N) (k : Fin (K + 1)),
      (labelPrior N K) {z | z i = k} = (K + 1 : ℝ≥0∞)⁻¹) ∧
    IsProbabilityMeasure (modelLaw (N := N) (K := K) α) ∧
    IsProbabilityMeasure (posterior (K := K) α x) ∧
    (posterior (K := K) α x =
      (cond (modelLaw (N := N) (K := K) α) {s | s.2 = x}).map Prod.fst) ∧
    (∀ z : Labels N K,
      0 < (posterior (K := K) α x) {s | s.1 = z} ∧
      (cond (posterior (K := K) α x) {s | s.1 = z}).map Prod.snd = frequencyDraw α x z) ∧
    (posterior (K := K) α x = ((posterior (K := K) α x).map Prod.snd).bind
      (fun p => (labelDraw x p).map (fun z => (z, p)))) ∧
    (∀ᵐ p ∂(posterior (K := K) α x).map Prod.snd, ∀ i, 0 < ∑ k, labelWeight x p i k) ∧
    (∀ (p : Frequencies K L J) (i : Fin N), (∑ k, labelWeight x p i k) ≠ 0 →
      ∀ k : Fin (K + 1), (labelDraw x p) {z | z i = k} =
        labelWeight x p i k / ∑ k', labelWeight x p i k') ∧
    (∃ κP κZ : Kernel (Labels N K × Frequencies K L J)
        (Labels N K × Frequencies K L J),
      (∀ s, κP s = (frequencyDraw α x s.1).map (fun p => (s.1, p))) ∧
      (∀ s, κZ s = (labelDraw x s.2).map (fun z => (z, s.2))) ∧
      IsMarkovKernel κP ∧ IsMarkovKernel κZ ∧
      Kernel.Invariant κP (posterior (K := K) α x) ∧
      Kernel.Invariant κZ (posterior (K := K) α x) ∧
      Kernel.Invariant (κZ.comp κP) (posterior (K := K) α x))

end WantedExt.Biology.StructureNoAdmixtureWanted
