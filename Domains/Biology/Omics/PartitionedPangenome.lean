/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LatentVariable.BernoulliMixture
public import MathlibExt.Probability.Distributions.CentroidBernoulli
public import MathlibExt.Probability.Statistics.InformationCriteria
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Partitioning gene presence/absence patterns with a multivariate Bernoulli mixture

PPanGGOLiN (Gautreau et al., PLoS Comput. Biol. 16(3), e1007732, 2020) classifies the gene
families of a set of genomes from the binary presence/absence matrix `X = (x_ij)`: `x_ij = 1`
if family `i` has at least one member in genome `j`. The rows `X_i` are modeled as independent
draws from a mixture of `K ≥ 3` multivariate Bernoulli laws in centroid–dispersion form,

$$P(X_i = x) = \sum_{k=1}^{K} \pi_k \prod_{j=1}^{N}
  \varepsilon_{kj}^{|x_j - \mu_{kj}|} (1 - \varepsilon_{kj})^{1 - |x_j - \mu_{kj}|},$$

with mixing proportions `π`, binary centroids `μ_k` and dispersions `ε_kj ∈ [0, 1/2]`.
The parameters are fitted by expectation-maximization from a triangular start, each
family goes to the partition whose posterior membership probability exceeds `1/2` (the shell if
there is none), and the number `K` of partitions is chosen with the integrated completed
likelihood `ICL(K) = BIC(K) + ∑_k ∑_i t_ik log t_ik`, where
`BIC(K) = log P_K(X | θ̂) - (1/2) dim(K) log F`, `dim(K) = K (N + 2)` with dispersions shared
within partitions, `F` is the number of families and `t_ik` are the posterior membership
probabilities.

Gautreau et al. label the partitions by position: partition `1` is persistent, partition `K` is
cloud and the remaining `K - 2` partitions are shell. Classifying a partition by whether its
centroid is all ones (persistent), all zeros (cloud) or neither (shell) is this module's own
convention (`partitionClass`). It agrees with the source's labels for the first and last
partitions at the triangular start (`partitionClass_initCentroid_zero` and
`partitionClass_initCentroid_last`), though not for intermediate partitions.

The partitions are indexed by `k : Fin K`; partition `k` here is partition `k + 1` of the source.
The joint weight `joint θ x k = π_k f_k(x)` is a latent-variable model in the sense of
`Cslib.MachineLearning.LatentVariable.ExpectationMaximization`, whose marginal, log-likelihood,
posterior and posterior entropy give the quantities of the source.

## Main definitions

* `presenceAbsence fam genome`: the presence/absence matrix of gene families.
* `Params K G`: mixing proportions, binary centroids and dispersions in `[0, 1/2]`, with `K ≥ 3`;
  `Params.SharedDispersion`, `Params.law`, `Params.matrixLaw` and `joint`.
* `PartitionClass`, `partitionClass`: persistent, shell and cloud partitions.
* `assign` and `familyClass`: the assignment of a family from its posterior membership
  probabilities.
* `initStep`, `initWeight`, `initCentroid` and `initDispersion`: the triangular initialization.
* `paramDim`, `freeParamDim`, `bicCriterion` and `iclCriterion`: the model-selection criteria.

## Main results

* `law_real_singleton` and `matrixLaw_real_singleton`: the probability of a pattern is the
  mixture formula, and the probability of a matrix is the product over its rows.
* `joint_eq_bernPMF`: each component is the product Bernoulli law
  `Cslib.MachineLearning.LatentVariable.BernoulliMixture.bernPMF` with success probability
  `1 - ε_kj` where `μ_kj = 1` and `ε_kj` where `μ_kj = 0`.
* `logLik_eq_log_matrixLaw`: the log-likelihood is the logarithm of the probability of the matrix
  when every row has nonzero probability.
* `posterior_eq_div`, `posterior_nonneg`, `posterior_le_one` and `sum_posterior`: the posterior
  membership probabilities are conditional probabilities of the partition given the pattern
  under the joint law; they lie in `[0, 1]` and, for a pattern of nonzero probability, sum to
  one.
* `assign_eq_some_iff`, `assign_eq_none_iff` and `posterior_lt_of_assign_eq_some`: with
  nonnegative probabilities summing to one, at most one partition exceeds `1/2`, and an assigned
  partition is the unique most probable one.
* `partitionClass_initCentroid_zero` and `partitionClass_initCentroid_last`: for `K ≥ 2` the
  triangular initialization starts partition `1` persistent, and for `K ≥ 1` and at least one
  genome it starts partition `K` cloud.
* `initDispersion_pos` and `initDispersion_le_one`: for `K ≥ 1` the initial dispersions lie in
  `(0, 1]`.
* `iclCriterion_eq`, `iclCriterion_eq_bicCriterion_sub_postEntropy` and
  `iclCriterion_le_bicCriterion`: the ICL formula, and ICL is BIC minus the posterior entropy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Real
open Cslib.MachineLearning.LatentVariable.ExpectationMaximization (marginal logLik posterior
  postEntropy)
open Cslib.MachineLearning.LatentVariable.BernoulliMixture (bernPMF)

namespace Domains.Biology.Omics.PartitionedPangenome

/-! ## Presence/absence data -/

/-- **Presence/absence matrix of gene families.** For genes of a finite type `Gene`, gene `g`
belonging to the family `fam g` and lying in the genome `genome g`, entry `(i, j)` is `true` if
some gene of family `i` lies in genome `j` and `false` otherwise: `x_ij = 1` if and only if family
`i` has at least one member in genome `j`. Row `i` is the pattern `X_i = (x_ij)_j` of family `i`.

Source: G. Gautreau, A. Bazin, M. Gachet, et al., "PPanGGOLiN: depicting microbial diversity via
a partitioned pangenome graph", PLoS Comput. Biol. 16(3) (2020), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model". -/
def presenceAbsence {Gene Fam G : Type*} [Fintype Gene] [DecidableEq Fam] [DecidableEq G]
    (fam : Gene → Fam) (genome : Gene → G) (i : Fam) (j : G) : Bool :=
  decide (∃ g, fam g = i ∧ genome g = j)

/-- **Entries of the presence/absence matrix.** For genes of a finite type with families `fam`
and genomes `genome`, a family `i` and a genome `j`, `presenceAbsence fam genome i j = true` if
and only if some gene `g` has `fam g = i` and `genome g = j`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model". -/
theorem presenceAbsence_eq_true_iff {Gene Fam G : Type*} [Fintype Gene] [DecidableEq Fam]
    [DecidableEq G] (fam : Gene → Fam) (genome : Gene → G) (i : Fam) (j : G) :
    presenceAbsence fam genome i j = true ↔ ∃ g, fam g = i ∧ genome g = j :=
  decide_eq_true_iff

/-! ## The mixture model -/

variable {K : ℕ} {G : Type*} [Fintype G]

/-- **Parameters of the PPanGGOLiN multivariate Bernoulli mixture.** For a number `K ≥ 3` of
partitions and genomes indexed by a finite type `G`, these are mixing proportions `weight`, a
probability mass function on `Fin K`, binary centroids `centroid k : G → Bool` and dispersions
`dispersion k j ∈ [0, 1]` with `dispersion k j ≤ 1/2`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model". -/
structure Params (K : ℕ) (G : Type*) where
  /-- There are at least three partitions. -/
  three_le : 3 ≤ K
  /-- The mixing proportions `π_k`. -/
  weight : PMF (Fin K)
  /-- The centroid `μ_k` of each partition. -/
  centroid : Fin K → G → Bool
  /-- The dispersion `ε_kj` of each partition in each genome. -/
  dispersion : Fin K → G → I
  /-- Every dispersion is at most `1/2`. -/
  dispersion_le_half : ∀ k j, (dispersion k j : ℝ) ≤ 1 / 2

/-- **Dispersions shared within partitions.** Parameters `θ` have shared dispersions when
`ε_kj = ε_kj'` for every partition `k` and all genomes `j` and `j'`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (the default constraint on
the dispersion vectors). -/
def Params.SharedDispersion (θ : Params K G) : Prop :=
  ∀ k j j', θ.dispersion k j = θ.dispersion k j'

/-- **Law of a presence/absence pattern.** For parameters `θ`, this is the mixture
`centroidBernoulliMixture θ.weight θ.centroid θ.dispersion` on `G → Bool`, that is
`∑ k, π_k • centroidBernoulli (μ_k) (ε_k)`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", first display. -/
noncomputable def Params.law (θ : Params K G) : Measure (G → Bool) :=
  centroidBernoulliMixture θ.weight θ.centroid θ.dispersion

/-- **Law of the presence/absence matrix.** For parameters `θ` and a number `F` of gene
families, this is the product measure on `Fin F → G → Bool` of `F` copies of `θ.law`:
`centroidBernoulliMixtureSample F θ.weight θ.centroid θ.dispersion`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (independent and identically
distributed rows). -/
noncomputable def Params.matrixLaw (θ : Params K G) (F : ℕ) : Measure (Fin F → G → Bool) :=
  centroidBernoulliMixtureSample F θ.weight θ.centroid θ.dispersion

/-- **Joint weight of a partition and a pattern.** For parameters `θ`, a pattern `x : G → Bool`
and a partition `k`, this is `(θ.weight k).toReal` times
`centroidBernoulliWeight (θ.centroid k) (θ.dispersion k) x`, that is
$\pi_k \prod_{j} \varepsilon_{kj}^{|x_j - \mu_{kj}|} (1 - \varepsilon_{kj})^{1 - |x_j - \mu_{kj}|}$,
the summand of the mixture formula.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", first display. -/
noncomputable def joint (θ : Params K G) (x : G → Bool) (k : Fin K) : ℝ :=
  (θ.weight k).toReal * centroidBernoulliWeight (θ.centroid k) (fun j => (θ.dispersion k j : ℝ)) x

/-- **Joint weights are nonnegative.** For parameters `θ`, a pattern `x` and a partition `k`,
`0 ≤ joint θ x k`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model". -/
theorem joint_nonneg (θ : Params K G) (x : G → Bool) (k : Fin K) : 0 ≤ joint θ x k := by
  rw [joint, centroidBernoulliWeight_eq_prod_ite]
  refine mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun j _ => ?_)
  have h0 := (θ.dispersion k j).2.1
  have h1 := (θ.dispersion k j).2.2
  split_ifs <;> linarith

/-- **Pattern probabilities are nonnegative.** For parameters `θ` and a pattern `x`,
`0 ≤ ∑ k, joint θ x k`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model". -/
theorem marginal_nonneg (θ : Params K G) (x : G → Bool) : 0 ≤ marginal joint θ x :=
  Finset.sum_nonneg fun k _ => joint_nonneg θ x k

/-- **Probability of a pattern.** For parameters `θ` and a pattern `x : G → Bool`, `θ.law` gives
`{x}` the probability
$$\sum_{k} \pi_k \prod_{j} \varepsilon_{kj}^{|x_j - \mu_{kj}|}
  (1 - \varepsilon_{kj})^{1 - |x_j - \mu_{kj}|},$$
the marginal `∑ k, joint θ x k` of the joint weight.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", first display. -/
theorem law_real_singleton (θ : Params K G) (x : G → Bool) :
    θ.law.real {x} = marginal joint θ x := by
  rw [Params.law, centroidBernoulliMixture_real_singleton]
  rfl

/-- **Probability of a presence/absence matrix.** For parameters `θ`, a number `F` of families
and a matrix `X : Fin F → G → Bool`, `θ.matrixLaw F` gives `{X}` the probability
`∏ i, ∑ k, joint θ (X i) k`, the product over the rows of their mixture probabilities.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" and "Selection of the
optimal number of partitions (K)" (log-likelihood display). -/
theorem matrixLaw_real_singleton (θ : Params K G) (F : ℕ) (X : Fin F → G → Bool) :
    (θ.matrixLaw F).real {X} = ∏ i, marginal joint θ (X i) := by
  rw [Params.matrixLaw, centroidBernoulliMixtureSample_real_singleton]
  rfl

/-- **Components as product Bernoulli laws.** For parameters `θ` over genomes `Fin N`, a pattern
`x` and a partition `k`, `joint θ x k = π_k * bernPMF p x`, where `bernPMF p x` is the product
over `j` of `p_j` if `x_j = 1` and `1 - p_j` if `x_j = 0`, with success probabilities
`p_j = 1 - ε_kj` if `μ_kj = 1` and `p_j = ε_kj` if `μ_kj = 0`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", first display. -/
theorem joint_eq_bernPMF {N : ℕ} (θ : Params K (Fin N)) (x : Fin N → Bool) (k : Fin K) :
    joint θ x k = (θ.weight k).toReal *
      bernPMF (fun j => if θ.centroid k j then 1 - (θ.dispersion k j : ℝ) else θ.dispersion k j)
        x := by
  rw [joint, centroidBernoulliWeight_eq_prod_ite, bernPMF]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  cases x j <;> cases θ.centroid k j <;> simp

/-- **The log-likelihood is the log-probability of the matrix.** For parameters `θ`, a number
`F` of families and a matrix `X : Fin F → G → Bool` whose rows all have nonzero probability
`∑ k, joint θ (X i) k ≠ 0`, the log-likelihood
`logLik joint X θ = ∑ i, log (∑ k, joint θ (X i) k)` equals `log ((θ.matrixLaw F).real {X})`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Selection of the optimal number of partitions (K)", log-likelihood display. -/
theorem logLik_eq_log_matrixLaw (θ : Params K G) {F : ℕ} (X : Fin F → G → Bool)
    (hX : ∀ i, marginal joint θ (X i) ≠ 0) :
    logLik joint X θ = log ((θ.matrixLaw F).real {X}) := by
  rw [matrixLaw_real_singleton, log_prod fun i _ => hX i]
  rfl

/-! ## Posterior membership probabilities -/

/-- **Posterior membership as a conditional probability.** For parameters `θ`, a pattern `x` and
a partition `k`, the posterior `posterior joint θ x k = joint θ x k / ∑ k', joint θ x k'` is the
probability of `{k} ×ˢ {x}` divided by that of `univ ×ˢ {x}` under the joint law of the
partition and the pattern, `centroidBernoulliMixtureJoint θ.weight θ.centroid θ.dispersion`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Partitioning of the P/A matrix" and "Selection of the optimal number of partitions (K)"
(posterior probabilities `p(z_i | X, θ̂, k)`). -/
theorem posterior_eq_div (θ : Params K G) (x : G → Bool) (k : Fin K) :
    posterior joint θ x k =
      (centroidBernoulliMixtureJoint θ.weight θ.centroid θ.dispersion).real ({k} ×ˢ {x}) /
        (centroidBernoulliMixtureJoint θ.weight θ.centroid θ.dispersion).real
          (Set.univ ×ˢ {x}) := by
  rw [centroidBernoulliMixtureJoint_real_singleton, centroidBernoulliMixtureJoint_real_univ_prod,
    centroidBernoulliMixture_real_singleton]
  rfl

/-- **Posterior membership probabilities are nonnegative.** For parameters `θ`, a pattern `x`
and a partition `k`, `0 ≤ posterior joint θ x k`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Partitioning of the P/A matrix". -/
theorem posterior_nonneg (θ : Params K G) (x : G → Bool) (k : Fin K) :
    0 ≤ posterior joint θ x k :=
  div_nonneg (joint_nonneg θ x k) (marginal_nonneg θ x)

/-- **Posterior membership probabilities are at most one.** For parameters `θ`, a pattern `x`
and a partition `k`, `posterior joint θ x k ≤ 1`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Partitioning of the P/A matrix". -/
theorem posterior_le_one (θ : Params K G) (x : G → Bool) (k : Fin K) :
    posterior joint θ x k ≤ 1 := by
  rcases (marginal_nonneg θ x).eq_or_lt with h | h
  · rw [posterior, ← h, div_zero]
    exact zero_le_one
  · rw [posterior, div_le_one h]
    exact Finset.single_le_sum (fun k' _ => joint_nonneg θ x k') (Finset.mem_univ k)

/-- **Posterior membership probabilities sum to one.** For parameters `θ` and a pattern `x` with
nonzero probability `∑ k, joint θ x k ≠ 0`, `∑ k, posterior joint θ x k = 1`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Partitioning of the P/A matrix". -/
theorem sum_posterior (θ : Params K G) (x : G → Bool) (hx : marginal joint θ x ≠ 0) :
    ∑ k, posterior joint θ x k = 1 := by
  simp only [posterior]
  rw [← Finset.sum_div]
  exact div_self hx

/-! ## Partitions and the assignment of families -/

/-- **Persistent, shell and cloud.** The three kinds of PPanGGOLiN partitions: `persistent`,
`shell` and `cloud`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model". -/
inductive PartitionClass
  /-- The persistent genome. -/
  | persistent
  /-- The shell genome. -/
  | shell
  /-- The cloud genome. -/
  | cloud
  deriving DecidableEq

/-- **Class of a partition from its centroid.** A centroid `μ : G → Bool` gives `persistent`
if `μ j = true` for every genome `j`, otherwise `cloud` if `μ j = false` for every `j`, and
`shell` otherwise. With no genomes the first condition holds and the class is `persistent`.
The three class names are those of Gautreau et al.; this classification rule by the centroid is
this module's convention, whereas the source labels the partitions by position.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (the class names
persistent, shell and cloud). -/
def partitionClass (μ : G → Bool) : PartitionClass :=
  if ∀ j, μ j = true then .persistent else if ∀ j, μ j = false then .cloud else .shell

/-- **Assignment of a family to a partition.** For membership probabilities `t : Fin K → ℝ` of
one family, this is `some k` for a partition `k` with `1/2 < t k` if one exists, and `none`
(assignment to the shell) if `t k ≤ 1/2` for every `k`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Partitioning of the P/A matrix". -/
noncomputable def assign (t : Fin K → ℝ) : Option (Fin K) := by
  classical
  exact if h : ∃ k, 1 / 2 < t k then some h.choose else none

private theorem eq_of_half_lt {t : Fin K → ℝ} (h0 : ∀ k, 0 ≤ t k) (hs : ∑ k, t k = 1)
    {a b : Fin K} (ha : 1 / 2 < t a) (hb : 1 / 2 < t b) : a = b := by
  classical
  by_contra hab
  have hle : ∑ k ∈ {a, b}, t k ≤ ∑ k, t k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => h0 k
  rw [Finset.sum_pair hab, hs] at hle
  linarith

/-- **The assigned partition is the one exceeding one half.** For membership probabilities
`t : Fin K → ℝ` with `0 ≤ t k` for every `k` and `∑ k, t k = 1`, and a partition `k`,
`assign t = some k` if and only if `1/2 < t k`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Partitioning of the P/A matrix". -/
theorem assign_eq_some_iff {t : Fin K → ℝ} (h0 : ∀ k, 0 ≤ t k) (hs : ∑ k, t k = 1)
    (k : Fin K) : assign t = some k ↔ 1 / 2 < t k := by
  unfold assign
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · exact fun hk => eq_of_half_lt h0 hs h.choose_spec hk
  · push Not at h
    simp only [false_iff, not_lt]
    exact h k

/-- **Families with no partition exceeding one half go to the shell.** For membership
probabilities `t : Fin K → ℝ`, `assign t = none` if and only if `t k ≤ 1/2` for every `k`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Partitioning of the P/A matrix". -/
theorem assign_eq_none_iff (t : Fin K → ℝ) : assign t = none ↔ ∀ k, t k ≤ 1 / 2 := by
  unfold assign
  split_ifs with h
  · simp only [false_iff, not_forall, not_le]
    exact h
  · push Not at h
    simpa using h

/-- **An assigned partition is the most probable one.** For membership probabilities
`t : Fin K → ℝ` with `0 ≤ t k` for every `k` and `∑ k, t k = 1`, if `assign t = some k`, then
`t k' < t k` for every partition `k' ≠ k`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Partitioning of the P/A matrix" (assignment to the most probable partition). -/
theorem posterior_lt_of_assign_eq_some {t : Fin K → ℝ} (h0 : ∀ k, 0 ≤ t k)
    (hs : ∑ k, t k = 1) {k : Fin K} (hk : assign t = some k) {k' : Fin K} (hk' : k' ≠ k) :
    t k' < t k := by
  classical
  have hlt := (assign_eq_some_iff h0 hs k).1 hk
  have hle : ∑ i ∈ {k, k'}, t i ≤ ∑ i, t i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => h0 i
  rw [Finset.sum_pair hk'.symm, hs] at hle
  linarith

/-- **Class of a gene family.** For centroids `μ : Fin K → G → Bool` and the membership
probabilities `t : Fin K → ℝ` of one family, this is `partitionClass (μ k)` if
`assign t = some k`, and `shell` if `assign t = none`. The three class names are those of
Gautreau et al.; classifying an assigned family by the centroid of its partition is this
module's convention (see `partitionClass`).

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Partitioning of the P/A matrix" (the class names persistent, shell and cloud). -/
noncomputable def familyClass (μ : Fin K → G → Bool) (t : Fin K → ℝ) : PartitionClass :=
  (assign t).elim .shell fun k => partitionClass (μ k)

/-! ## The triangular initialization -/

/-- **Step of the triangular initialization.** For `K` partitions, `s = 1 / ⌈K / 2⌉`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (triangular
initialization). -/
noncomputable def initStep (K : ℕ) : ℝ :=
  1 / (⌈(K : ℝ) / 2⌉₊ : ℝ)

/-- **Initial mixing proportions.** For `K` partitions, `π_k = 1 / K` for every `k`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (equiprobable proportions).
-/
noncomputable def initWeight (K : ℕ) (_k : Fin K) : ℝ :=
  1 / K

/-- **Initial centroids.** For `K` partitions, partition `k : Fin K` (partition `k + 1` of the
source) starts with the centroid that is `true` in every genome if `k + 1 ≤ K / 2` and `false`
in every genome otherwise; this is its value in each genome.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (triangular
initialization). -/
noncomputable def initCentroid (K : ℕ) (k : Fin K) : Bool :=
  decide (((k : ℕ) : ℝ) + 1 ≤ (K : ℝ) / 2)

/-- **Initial dispersions.** For `K` partitions with step `s = initStep K`, partition `k : Fin K`
(partition `k + 1` of the source) starts with the dispersion `s (k + 1)` in every genome if
`k + 1 ≤ K / 2` and `s (K - (k + 1) + 1)` otherwise.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (triangular
initialization). -/
noncomputable def initDispersion (K : ℕ) (k : Fin K) : ℝ :=
  if ((k : ℕ) : ℝ) + 1 ≤ (K : ℝ) / 2 then initStep K * (((k : ℕ) : ℝ) + 1)
  else initStep K * ((K : ℝ) - (((k : ℕ) : ℝ) + 1) + 1)

/-- **The initial mixing proportions sum to one.** For `K ≥ 1` partitions,
`∑ k, initWeight K k = 1`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model". -/
theorem sum_initWeight {K : ℕ} (hK : 0 < K) : ∑ k, initWeight K k = 1 := by
  have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  simp [initWeight, this]

/-- **The first partition starts persistent.** For `K ≥ 2` partitions and genomes indexed by a
finite type, the initial centroid of partition `0` (partition `1` of the source), equal to
`initCentroid K 0` in every genome, has class `persistent`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (the persistent genome is
the first partition). -/
theorem partitionClass_initCentroid_zero {K : ℕ} (hK : 2 ≤ K) :
    partitionClass (fun _ : G => initCentroid K ⟨0, by omega⟩) = .persistent := by
  have h : initCentroid K ⟨0, by omega⟩ = true := by
    rw [initCentroid, decide_eq_true_iff]
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    push_cast
    linarith
  simp [partitionClass, h]

/-- **The last partition starts cloud.** For `K ≥ 1` partitions and a nonempty finite type of
genomes, the initial centroid of partition `K - 1` (partition `K` of the source), equal to
`initCentroid K (K - 1)` in every genome, has class `cloud`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (the cloud genome is the
last partition). -/
theorem partitionClass_initCentroid_last [Nonempty G] {K : ℕ} (hK : 0 < K) :
    partitionClass (fun _ : G => initCentroid K ⟨K - 1, by omega⟩) = .cloud := by
  have h : initCentroid K ⟨K - 1, by omega⟩ = false := by
    rw [initCentroid, decide_eq_false_iff_not, not_le]
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  simp [partitionClass, h]

private theorem ceil_half_pos {K : ℕ} (hK : 0 < K) : (0 : ℝ) < ⌈(K : ℝ) / 2⌉₊ := by
  have : (0 : ℝ) < K := by exact_mod_cast hK
  exact_mod_cast Nat.ceil_pos.2 (by positivity)

/-- **Initial dispersions are positive.** For `K ≥ 1` partitions, `0 < initDispersion K k` for
every partition `k`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (triangular
initialization). -/
theorem initDispersion_pos {K : ℕ} (hK : 0 < K) (k : Fin K) : 0 < initDispersion K k := by
  have hs : 0 < initStep K := one_div_pos.2 (ceil_half_pos hK)
  have hk : ((k : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast k.isLt
  unfold initDispersion
  split_ifs
  · positivity
  · exact mul_pos hs (by linarith)

/-- **Initial dispersions are at most one.** For `K ≥ 1` partitions, `initDispersion K k ≤ 1`
for every partition `k`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (triangular
initialization). -/
theorem initDispersion_le_one {K : ℕ} (hK : 0 < K) (k : Fin K) : initDispersion K k ≤ 1 := by
  have hc := ceil_half_pos hK
  have hceil : (K : ℝ) / 2 ≤ ⌈(K : ℝ) / 2⌉₊ := Nat.le_ceil _
  unfold initDispersion initStep
  split_ifs with h
  · rw [one_div_mul_eq_div, div_le_one hc]
    linarith
  · rw [one_div_mul_eq_div, div_le_one hc]
    push Not at h
    have hk : (k : ℕ) < K := k.isLt
    have key : K - (k : ℕ) ≤ ⌈(K : ℝ) / 2⌉₊ := by
      have h1 : ((K - (k : ℕ) - 1 : ℕ) : ℝ) < ⌈(K : ℝ) / 2⌉₊ := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hk.le]
        push_cast
        linarith
      have h2 : K - (k : ℕ) - 1 < ⌈(K : ℝ) / 2⌉₊ := by exact_mod_cast h1
      omega
    have key' : ((K - (k : ℕ) : ℕ) : ℝ) ≤ ⌈(K : ℝ) / 2⌉₊ := by exact_mod_cast key
    rw [Nat.cast_sub hk.le] at key'
    linarith

/-! ## Choosing the number of partitions -/

/-- **Dimension of the parameter space with shared dispersions.** For `K` partitions and `N`
genomes, `dim(K) = K (N + 2)`, the dimension used when the dispersions are shared within
partitions.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Selection of the optimal number of partitions (K)". -/
def paramDim (K N : ℕ) : ℕ :=
  K * (N + 2)

/-- **Dimension of the parameter space with free dispersions.** For `K` partitions and `N`
genomes, `dim(K) = K (2 N + 1)`, the dimension used when every dispersion `ε_kj` is free.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Selection of the optimal number of partitions (K)". -/
def freeParamDim (K N : ℕ) : ℕ :=
  K * (2 * N + 1)

/-- **BIC of a PPanGGOLiN fit.** For parameters `θ` (the estimate `θ̂` in the source) over
genomes indexed by a finite type `G` with `N = card G`, and a presence/absence matrix
`X : Fin F → G → Bool`, this is `bic (logLik joint X θ) (paramDim K N) F`, where
`logLik joint X θ = ∑ i, log (∑ k, joint θ (X i) k)`. The penalty uses the shared-dispersion
dimension `paramDim K N = K (N + 2)` (`Params.SharedDispersion`), whether or not `θ` shares its
dispersions.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Selection of the optimal number of partitions (K)". -/
noncomputable def bicCriterion (θ : Params K G) {F : ℕ} (X : Fin F → G → Bool) : ℝ :=
  bic (logLik joint X θ) (paramDim K (Fintype.card G)) F

/-- **ICL of a PPanGGOLiN fit.** For parameters `θ` (the estimate `θ̂` in the source) over
genomes indexed by a finite type `G` with `N = card G`, and a presence/absence matrix
`X : Fin F → G → Bool`, this is `icl (logLik joint X θ) (paramDim K N) F t` with the posterior
membership probabilities `t i k = posterior joint θ (X i) k`. As in `bicCriterion`, the penalty
uses the shared-dispersion dimension `paramDim K N = K (N + 2)` (`Params.SharedDispersion`),
whether or not `θ` shares its dispersions.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Selection of the optimal number of partitions (K)". -/
noncomputable def iclCriterion (θ : Params K G) {F : ℕ} (X : Fin F → G → Bool) : ℝ :=
  icl (logLik joint X θ) (paramDim K (Fintype.card G)) F fun i k => posterior joint θ (X i) k

/-- **The ICL formula.** For parameters `θ` over genomes indexed by a finite type `G` with
`N = card G`, and a matrix `X : Fin F → G → Bool`, `iclCriterion θ X` equals
$$\sum_{i} \log \sum_{k} \pi_k \prod_{j} \varepsilon_{kj}^{|X_{ij} - \mu_{kj}|}
  (1 - \varepsilon_{kj})^{1 - |X_{ij} - \mu_{kj}|}
  - \tfrac12 K (N + 2) \log F + \sum_{i} \sum_{k} t_{ik} \log t_{ik},$$
where `t_ik = posterior joint θ (X i) k`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Selection of the optimal number of partitions (K)". -/
theorem iclCriterion_eq (θ : Params K G) {F : ℕ} (X : Fin F → G → Bool) :
    iclCriterion θ X = ∑ i, log (∑ k, (θ.weight k).toReal *
        centroidBernoulliWeight (θ.centroid k) (fun j => (θ.dispersion k j : ℝ)) (X i)) -
      ((K * (Fintype.card G + 2) : ℕ) : ℝ) / 2 * log F +
      ∑ i, ∑ k, posterior joint θ (X i) k * log (posterior joint θ (X i) k) := by
  rw [iclCriterion, icl_eq_bic_add_sum_mul_log]
  rfl

/-- **ICL is BIC minus the posterior entropy.** For parameters `θ` and a presence/absence matrix
`X : Fin F → G → Bool`, `iclCriterion θ X = bicCriterion θ X - postEntropy joint X θ`, where
`postEntropy joint X θ = -∑ i, ∑ k, t i k * log (t i k)` with
`t i k = posterior joint θ (X i) k`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Selection of the optimal number of partitions (K)" (ICL as BIC penalized by the entropy). -/
theorem iclCriterion_eq_bicCriterion_sub_postEntropy (θ : Params K G) {F : ℕ}
    (X : Fin F → G → Bool) : iclCriterion θ X = bicCriterion θ X - postEntropy joint X θ := by
  rw [iclCriterion, icl_eq_bic_add_sum_mul_log, bicCriterion, postEntropy, sub_neg_eq_add]

/-- **The ICL of a PPanGGOLiN fit is at most its BIC.** For parameters `θ` and a
presence/absence matrix `X : Fin F → G → Bool`, `iclCriterion θ X ≤ bicCriterion θ X`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Selection of the optimal number of partitions (K)" (ICL as BIC penalized by the entropy). -/
theorem iclCriterion_le_bicCriterion (θ : Params K G) {F : ℕ} (X : Fin F → G → Bool) :
    iclCriterion θ X ≤ bicCriterion θ X :=
  icl_le_bic _ _ _ (fun i k => posterior_nonneg θ (X i) k) fun i k => posterior_le_one θ (X i) k

end Domains.Biology.Omics.PartitionedPangenome
