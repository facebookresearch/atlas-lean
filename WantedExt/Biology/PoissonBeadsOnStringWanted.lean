/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace WantedExt.Biology.PoissonBeadsOnStringWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

abbrev Bead := EuclideanSpace ℝ (Fin 3)

abbrev Configuration (n : ℕ) := Fin n → Bead

/-- One observation for each distinct unordered pair of loci. -/
abbrev LocusPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

abbrev ContactCounts (n : ℕ) := LocusPair n → ℕ

/-- Boundaries of consecutive genomic loci of common size `size`. -/
def genomicBoundary (start size : ℝ) (i : ℕ) : ℝ := start + i * size

def genomicLocus {n : ℕ} (start size : ℝ) (i : Fin n) : Set ℝ :=
  Set.Ico (genomicBoundary start size i.val) (genomicBoundary start size (i.val + 1))

structure Covariates (n : ℕ) where
  ends : Fin n → ℕ
  gc : Fin n → ℝ
  mappability : Fin n → ℝ

structure Coefficients where
  intercept : ℝ
  distance : ℝ
  enzyme : ℝ
  gc : ℝ
  mappability : ℝ

noncomputable def beadDistance {n : ℕ} (X : Configuration n) (p : LocusPair n) : ℝ :=
  ‖X p.val.1 - X p.val.2‖

noncomputable def logRate {n : ℕ} (X : Configuration n) (z : Covariates n)
    (β : Coefficients) (p : LocusPair n) : ℝ :=
  β.intercept + β.distance * Real.log (beadDistance X p) +
    β.enzyme * Real.log ((z.ends p.val.1 : ℝ) * (z.ends p.val.2 : ℝ)) +
    β.gc * Real.log (z.gc p.val.1 * z.gc p.val.2) +
    β.mappability * Real.log (z.mappability p.val.1 * z.mappability p.val.2)

noncomputable def rate {n : ℕ} (X : Configuration n) (z : Covariates n)
    (β : Coefficients) (p : LocusPair n) : ℝ≥0 :=
  ⟨Real.exp (logRate X z β p), (Real.exp_pos _).le⟩

noncomputable def contactLaw {n : ℕ} (X : Configuration n) (z : Covariates n)
    (β : Coefficients) : Measure (ContactCounts n) :=
  Measure.pi (fun p => poissonMeasure (rate X z β p))

noncomputable def likelihood {n : ℕ} (X : Configuration n) (z : Covariates n)
    (β : Coefficients) (U : ContactCounts n) : ℝ :=
  ∏ p : LocusPair n,
    (rate X z β p : ℝ) ^ U p * Real.exp (-(rate X z β p : ℝ)) / (U p).factorial

/-- Unnormalized posterior weight; the structure prior may be an improper constant weight. -/
noncomputable def posteriorWeight {n : ℕ} (X : Configuration n) (z : Covariates n)
    (β : Coefficients) (U : ContactCounts n) (structurePrior : Configuration n → ℝ≥0)
    (coefficientPrior : Coefficients → ℝ≥0) : ℝ :=
  likelihood X z β U * (structurePrior X : ℝ) * (coefficientPrior β : ℝ)

noncomputable def similarity {n : ℕ} (X : Configuration n) (c : ℝ)
    (Q : Bead ≃ₗᵢ[ℝ] Bead) (t : Bead) : Configuration n :=
  fun i => c • Q (X i) + t

noncomputable def scaledCoefficients (β : Coefficients) (c : ℝ) : Coefficients :=
  { β with intercept := β.intercept - β.distance * Real.log c }

/-- The Poisson beads-on-a-string model for Hi-C counts on finitely many consecutive genomic
loci of equal positive size. Beads lie in Euclidean three-space, restriction-end counts are
natural numbers, and GC content and mappability are mean fractions. Distinct bead positions
and positive covariates specify the ordinary domain of the logarithmic regression; GC content
and mappability are at most one. Definitions outside that domain retain Lean's totalized log.

Counts for distinct unordered pairs are mutually independent Poisson variables with the
five-term log-rate regression and a negative distance coefficient. Their joint mass is the
likelihood product. A constant positive structure-prior weight gives posterior weight
proportional to the likelihood times the coefficient-prior weight. This does not assert that
an improper prior yields a normalizable posterior.

Every positive scale, orthogonal transformation (including reflections), and translation
preserves rates and likelihood when the intercept is adjusted by minus the distance coefficient
times the log scale. Distances scale by the same factor, and a nonunit scale changes each
positive distance. This is a similarity ambiguity: absolute scale requires information outside
this likelihood; uniqueness modulo similarities and posterior invariance are not asserted.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu,
"Bayesian inference of spatial organizations of chromosomes", PLoS Computational Biology 9
(2013), e1002893, Methods, "The BACH algorithm", https://doi.org/10.1371/journal.pcbi.1002893. -/
public theorem_wanted poissonBeadsOnString_model (n : ℕ) (start size : ℝ) (hsize : 0 < size)
    (X : Configuration n) (hX : Function.Injective X) (z : Covariates n)
    (hends : ∀ i, 0 < z.ends i) (hgc : ∀ i, 0 < z.gc i ∧ z.gc i ≤ 1)
    (hmap : ∀ i, 0 < z.mappability i ∧ z.mappability i ≤ 1)
    (β : Coefficients) (hβ : β.distance < 0) (U : ContactCounts n)
    (structurePrior : Configuration n → ℝ≥0) (coefficientPrior : Coefficients → ℝ≥0)
    (k : ℝ≥0) (hk : 0 < k) (hflat : ∀ Y, structurePrior Y = k) :
    (∀ i : Fin n, genomicBoundary start size (i.val + 1) -
      genomicBoundary start size i.val = size) ∧
    (∀ p : LocusPair n, 0 < beadDistance X p ∧
      0 < (rate X z β p : ℝ) ∧ Real.log (rate X z β p : ℝ) = logRate X z β p) ∧
    IsProbabilityMeasure (contactLaw X z β) ∧
    iIndepFun (fun p : LocusPair n => fun V : ContactCounts n => V p) (contactLaw X z β) ∧
    (∀ p : LocusPair n, HasLaw (fun V : ContactCounts n => V p)
      (poissonMeasure (rate X z β p)) (contactLaw X z β)) ∧
    (contactLaw X z β).real {U} = likelihood X z β U ∧
    (∀ (Y : Configuration n) (γ : Coefficients),
      posteriorWeight Y z γ U structurePrior coefficientPrior =
        (k : ℝ) * (likelihood Y z γ U * (coefficientPrior γ : ℝ))) ∧
    (∀ (c : ℝ), 0 < c → ∀ (Q : Bead ≃ₗᵢ[ℝ] Bead) (t : Bead),
      (∀ p : LocusPair n, beadDistance (similarity X c Q t) p = c * beadDistance X p) ∧
      (∀ p : LocusPair n,
        rate (similarity X c Q t) z (scaledCoefficients β c) p = rate X z β p) ∧
      likelihood (similarity X c Q t) z (scaledCoefficients β c) U = likelihood X z β U ∧
      (c ≠ 1 → ∀ p : LocusPair n,
        beadDistance (similarity X c Q t) p ≠ beadDistance X p))

end WantedExt.Biology.PoissonBeadsOnStringWanted
