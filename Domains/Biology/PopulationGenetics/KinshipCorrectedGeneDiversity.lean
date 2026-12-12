/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! # Kinship-corrected gene diversity estimator -/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationGenetics.KinshipCorrectedGeneDiversity

open scoped BigOperators

/-- The allele copies of individuals with possibly different ploidies. -/
abbrev Copy {n : ℕ} (m : Fin n → ℕ) := Σ k : Fin n, Fin (m k)

/-- The observed allele type of copy `c` is the type of its class label, `types (classes c)`;
copies with the same label therefore carry the same type. -/
def observedTypes {I n : ℕ} (m : Fin n → ℕ)
    (classes : Copy m → Copy m) (types : Copy m → Fin I) : Copy m → Fin I :=
  types ∘ classes

/-- The class assignment has law `q`; conditional on that assignment, class types are independent
draws with frequencies `p`, for a probability vector `p`. Labels unused by the assignment are
harmless auxiliary draws. Every partition of the finite set of copies admits such labels. -/
def IBDClassModel {I n : ℕ} (m : Fin n → ℕ) (p : Fin I → ℝ)
    (q : PMF (Copy m → Copy m))
    (μ : PMF ((Copy m → Copy m) × (Copy m → Fin I))) : Prop :=
  ∀ classes types, (μ (classes, types)).toReal =
    (q classes).toReal * ∏ c : Copy m, p (types c)

/-- The indicator that a copy carries allele `i`. -/
def alleleIndicator {I n : ℕ} (m : Fin n → ℕ) (a : Copy m → Fin I)
    (c : Copy m) (i : Fin I) : ℝ :=
  if a c = i then 1 else 0

/-- The observed fraction of the copies of individual `k` carrying allele `i`. -/
def alleleFraction {I n : ℕ} (m : Fin n → ℕ) (a : Copy m → Fin I)
    (k : Fin n) (i : Fin I) : ℝ :=
  (1 / (m k : ℝ)) * ∑ t : Fin (m k), alleleIndicator m a ⟨k, t⟩ i

/-- Gene diversity at a locus with allele frequencies `p`: `1 - ∑ i, p i ^ 2`. -/
def populationGeneDiversity {I : ℕ} (p : Fin I → ℝ) : ℝ :=
  1 - ∑ i, p i ^ 2

/-- The weighted sum `∑ k, w k * X_k(i)` of the individuals' allele fractions
`X_k(i) = alleleFraction m a k i`, with weights fixed in advance. -/
def linearAlleleFrequency {I n : ℕ} (m : Fin n → ℕ) (w : Fin n → ℝ)
    (a : Copy m → Fin I) (i : Fin I) : ℝ :=
  ∑ k, w k * alleleFraction m a k i

/-- The probability that two copies belong to the same IBD class. -/
def copyIBDProbability {n : ℕ} (m : Fin n → ℕ) (q : PMF (Copy m → Copy m))
    (c d : Copy m) : ℝ :=
  ∑ classes : Copy m → Copy m,
    if classes c = classes d then (q classes).toReal else 0

/-- Kinship from uniform, independent copy draws, including draws from the same individual. -/
def kinshipMatrix {n : ℕ} (m : Fin n → ℕ) (q : PMF (Copy m → Copy m)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun j k => (1 / (m j : ℝ)) * (1 / (m k : ℝ)) *
    ∑ t : Fin (m j), ∑ u : Fin (m k), copyIBDProbability m q ⟨j, t⟩ ⟨k, u⟩

/-- The quadratic form `wᵀ K w`, the weighted mean kinship. -/
def weightedMeanKinship {n : ℕ} (w : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  dotProduct w (K.mulVec w)

/-- `wᵀ K w = ∑ j, ∑ k, w j * w k * K j k`, a sum over all ordered pairs, `j = k` included. -/
theorem weightedMeanKinship_eq_sum {n : ℕ} (w : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    weightedMeanKinship w K = ∑ j, ∑ k, w j * w k * K j k := by
  rw [weightedMeanKinship, Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]
  simp only [mul_comm, mul_left_comm]

/-- The kinship-corrected gene diversity estimator for a finite nonempty locus and sample,
with normalized population frequencies, arbitrary positive integer ploidies, and the
identity-by-descent class model. Observed copy types are `observedTypes m classes types`;
their indicators give `X_k(i) = (1 / m_k) ∑_t A_kt(i)`. Population diversity is
`populationGeneDiversity p = 1 - ∑_i p_i²`.

Weights are fixed real values, supplied before observations, lie in `[0,1]`, and sum to one.
The supplied symmetric kinship matrix agrees with independent uniform copy draws under the
class law, including its diagonal. With `breve p_i = ∑_k w_k X_k(i)` and
`rho₂ = ∑_j ∑_k w_j w_k K_jk = wᵀ K w`, the estimator is
`(1 / (1 - rho₂)) * (1 - ∑_i breve p_i²)` when `rho₂ < 1`.
Its value is `none` otherwise, in particular at `rho₂ = 1`.
The estimator is a statistic on all observed copy-type assignments; no unbiasedness or
optimality assertion is included.

Source: A. M. Harris and M. DeGiorgio, "An unbiased estimator of gene diversity with improved
variance for samples containing related and inbred individuals of any ploidy",
G3: Genes, Genomes, Genetics 7(2) (2017), 671–691, Introduction Eq. (1), Methods Eq. (5),
Proposition 1 Eq. (6) and Corollary 2 Eq. (7), https://doi.org/10.1534/g3.116.037168,
PMCID PMC5295611. -/
public def kinshipCorrectedGeneDiversity (I n : ℕ) (_hI : 0 < I) (_hn : 0 < n)
    (p : Fin I → ℝ) (_hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (_hp_sum : ∑ i, p i = 1)
    (m : Fin n → ℕ) (_hm : ∀ k, 0 < m k)
    (q : PMF (Copy m → Copy m))
    (μ : PMF ((Copy m → Copy m) × (Copy m → Fin I))) (_hIBD : IBDClassModel m p q μ)
    (K : Matrix (Fin n) (Fin n) ℝ) (_hK : K = kinshipMatrix m q)
    (_hK_symm : ∀ j k, K j k = K k j) (_hK_bounds : ∀ j k, 0 ≤ K j k ∧ K j k ≤ 1)
    (w : Fin n → ℝ) (_hw : ∀ k, 0 ≤ w k ∧ w k ≤ 1) (_hw_sum : ∑ k, w k = 1) :
    (Copy m → Fin I) → Option ℝ :=
  fun a =>
    if weightedMeanKinship w K < 1 then
      some ((1 / (1 - weightedMeanKinship w K)) *
        (1 - ∑ i, linearAlleleFrequency m w a i ^ 2))
    else none

end Domains.Biology.PopulationGenetics.KinshipCorrectedGeneDiversity
