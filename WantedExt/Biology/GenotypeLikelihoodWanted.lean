/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section

namespace WantedExt.Biology.GenotypeLikelihoodWanted

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- The first `l` of `k` reads report reference (`true`), and the rest alternative (`false`).
Read index `j : Fin k` corresponds to base `j.val + 1` in the source. -/
def orderedReads (k l : ℕ) : Fin k → Bool :=
  fun j => decide (j.val < l)

/-- Observed-read law conditional on a fixed reference dosage `g` among `m` copies.
Copies numbered below `g` carry reference. Each read `j` independently draws a uniform copy
and an independent error flag that is `true` with probability `ε j`; a true flag flips the
sampled allele. -/
noncomputable def readLaw (m g k : ℕ) (ε : Fin k → unitInterval) :
    Measure (Fin k → Bool) :=
  Measure.map
    (fun x : Fin k → Fin m × Bool =>
      fun j => Bool.xor (decide ((x j).1.val < g)) (x j).2)
    (Measure.pi fun j : Fin k =>
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).prod
        (bernoulliMeasure true false (ε j)))

/-- The likelihood of `k` ordered reads of which the first `l` report reference: `1 / m ^ k`
times the product, over reads `j` with `j.val < l`, of `(m - g) ε j + g (1 - ε j)` and the
product, over reads `j` with `l ≤ j.val`, of `(m - g) (1 - ε j) + g ε j`, computed in `ℝ`. -/
noncomputable def likelihoodFormula (m g k l : ℕ) (ε : Fin k → unitInterval) : ℝ :=
  1 / (m : ℝ) ^ k *
    (∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < l),
      (((m : ℝ) - g) * (ε j : ℝ) + g * (1 - (ε j : ℝ)))) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin k => l ≤ j.val),
      (((m : ℝ) - g) * (1 - (ε j : ℝ)) + g * (ε j : ℝ)))

/-- Joint read law of `n` independent samples: the product measure over samples `i` of
`readLaw (m i) (g i) (k i) (ε i)`, each sample conditional on its own fixed ploidy, reference
dosage, read depth and error rates. -/
noncomputable def jointReadLaw (n : ℕ) (m g k : Fin n → ℕ)
    (ε : (i : Fin n) → Fin (k i) → unitInterval) :
    Measure ((i : Fin n) → Fin (k i) → Bool) :=
  Measure.pi fun i => readLaw (m i) (g i) (k i) (ε i)

/-- For each sample with positive ploidy, valid reference dosage and ordered biallelic reads,
the conditional read-vector likelihood is `likelihoodFormula`: `m⁻ᵏ` times the product of
`(m-g)εⱼ + g(1-εⱼ)` for reference reads and `(m-g)(1-εⱼ) + gεⱼ` for alternative reads.
The joint likelihood of finitely many independent samples is the product of their likelihoods.
The `unitInterval` error rates allow both endpoints, and read coverage may be zero.
The product laws specify independent chromosome draws as well as independent errors,
with errors independent of the chromosome draws, conditional on the fixed genotypes.

Source: H. Li, "A statistical framework for SNP calling, mutation discovery, association
mapping and population genetical parameter estimation from sequencing data", Bioinformatics
27 (2011), 2987–2993, Section 2.2, Equation (2), and Section 2.1 (independence),
https://doi.org/10.1093/bioinformatics/btr509. -/
public theorem_wanted genotype_likelihood (n : ℕ) (m g k l : Fin n → ℕ)
    (ε : (i : Fin n) → Fin (k i) → unitInterval)
    (hm : ∀ i, 1 ≤ m i) (hg : ∀ i, g i ≤ m i) (hl : ∀ i, l i ≤ k i) :
    (∀ i, (readLaw (m i) (g i) (k i) (ε i)).real {orderedReads (k i) (l i)} =
      likelihoodFormula (m i) (g i) (k i) (l i) (ε i)) ∧
    (jointReadLaw n m g k ε).real {fun i => orderedReads (k i) (l i)} =
      ∏ i, (readLaw (m i) (g i) (k i) (ε i)).real {orderedReads (k i) (l i)}

end WantedExt.Biology.GenotypeLikelihoodWanted
