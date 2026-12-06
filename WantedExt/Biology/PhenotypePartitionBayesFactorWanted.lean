/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Partition Bayes factors for direct and indirect phenotype association

Let `g` be the genotype at a variant and `Y = (Y₁, …, Y_d)` a vector of measured
phenotypes. A partition `γ = (U, D, I)` splits the phenotype indices into disjoint
sets of unassociated, directly associated and indirectly associated traits, with
`I = ∅` whenever `D = ∅` (`TraitPartition`). The model attached to `γ` satisfies
(C1) `Y_U` is independent of `g` and (C2) `Y_I` is conditionally independent of `g`
given `(Y_U, Y_D)`; with fully specified (prior-integrated) conditional
distributions (`PartitionDensities`), its likelihood factorizes as
`p(Y | g, γ) = p(Y_U) p(Y_D | Y_U, g) p(Y_I | Y_U, Y_D)` (`assocLikelihood`). The
global null `H₀` (no association) is `γ₀ = ({1, …, d}, ∅, ∅)`, with
`p(Y | g, H₀) = p(Y_U) p(Y_D | Y_U) p(Y_I | Y_U, Y_D)` for any split
(`nullLikelihood`, taking the shared value `L₀` in `hnull`).

**Partitions are conditional tests.** The Bayes factor of `γ` against `H₀` is
`BF_γ = p(Y | g, γ) / p(Y | g, H₀) = p(Y_D | Y_U, g) / p(Y_D | Y_U)`, the Bayes
factor for association of `Y_D` with `g` controlling for `Y_U` and ignoring `Y_I`
(first conjunct of `partitionBayesFactor_conditional_averaged_marginals`). Univariate tests
(`U = ∅`, `D` a single trait, `I` its complement), conditional tests (`U` the
complement of a single trait, `D` that trait, `I = ∅`) and the full multivariate
test (`U = I = ∅`, `D` everything) are instances with the corresponding
`(U, D, I)`.

**Model averaging.** With prior weights `w_γ` over the non-null partitions
(`hNonNull`), normalized to sum to one (`hwnorm`), the overall evidence against
the global null is `BF_av = ∑_{γ ≠ γ₀} w_γ BF_γ` (`averagedBayesFactor`, second
conjunct), the posterior odds are
`Pr(H₀ᶜ | Y) / Pr(H₀ | Y) = (π₀ᶜ / π₀) BF_av` (third conjunct, with `π₁ = π₀ᶜ`
by `hπsum`), and the posterior on `γ` over all partitions, null included
(`fullPosterior`: null prior `π₀` with likelihood `L₀`, non-null prior `π₁ * w`
with the association likelihoods), gives, for each trait, marginal probabilities
of lying in `U`, `D` or `I` (`marginalUnassoc`, `marginalDirect`,
`marginalIndirect`, fourth conjunct). The null puts every trait in `U`, so the
unassociated marginal adds the null posterior mass.

Traits and the averaged family of partitions are finite (`Fintype ι`,
`Fintype κ`), as are the page's `d` traits and sums. The positivity hypotheses
(`hU`, `hD₀`, `hI`, `hπ₀`, `hπ₁`) and the nonnegativity of the weights (`hw`)
and of the alternative conditional densities (`hD`) are the standard regularity
conditions making each ratio a genuine Bayes factor; the page assumes fully
specified conditional distributions. A zero alternative likelihood gives a valid
zero Bayes factor, and the full-posterior normalization `π₀ * L₀ + π₁ * L₁`
stays positive from `hπ₀` and `L₀ > 0` (via `hnull`) even when every alternative
likelihood is zero. The hypothesis `hπsum` makes `π₀` and `π₁` genuine prior
probabilities, so `π₁` is the page's `π₀ᶜ = 1 - π₀`.

Sources: M. Stephens, "A unified framework for association analysis with multiple
related phenotypes", PLoS ONE 8(7) (2013) e65245, conditions C1–C2 and Eqs (1), (2),
(5)–(9), `https://doi.org/10.1371/journal.pone.0065245`; correction, PLoS ONE 14(3) (2019)
e0213951 (to Eq (4), used in deriving Eq (7)).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Disjoint

@[expose] public section

namespace WantedExt.Biology.PhenotypePartitionBayesFactorWanted

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α Γ κ : Type*} [Fintype κ]

/-- A partition of phenotype indices into unassociated (`U`), directly associated
(`D`) and indirectly associated (`I`) traits: pairwise disjoint sets covering all
indices, with no indirect traits when nothing is directly associated. -/
structure TraitPartition (ι : Type*) [Fintype ι] [DecidableEq ι] where
  U : Finset ι
  D : Finset ι
  I : Finset ι
  disjoint_UD : Disjoint U D
  disjoint_UI : Disjoint U I
  disjoint_DI : Disjoint D I
  cover : U ∪ D ∪ I = Finset.univ
  indirect_of_direct : D = ∅ → I = ∅

/-- Four real-valued functions attached to a partition, read as fully specified
(prior-integrated) conditional densities: $p(Y_U)$ of the unassociated traits (C1, hence no
genotype argument), $p(Y_D \mid Y_U, g)$ and $p(Y_D \mid Y_U)$ of the directly associated
traits given the unassociated ones, with (`pD`) and without (`pD₀`) the genotype, and
$p(Y_I \mid Y_U, Y_D)$ of the indirectly associated traits (C2, hence shared by both
models). The structure imposes no nonnegativity or normalization; the module's theorem
assumes the positivity it uses at the observed data. -/
structure PartitionDensities {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : TraitPartition ι) (α Γ : Type*) where
  pU : (↥(γ.U) → α) → ℝ
  pD : (↥(γ.U) → α) → (↥(γ.D) → α) → Γ → ℝ
  pD₀ : (↥(γ.U) → α) → (↥(γ.D) → α) → ℝ
  pI : (↥(γ.U) → α) → (↥(γ.D) → α) → (↥(γ.I) → α) → ℝ

/-- Likelihood of the observed phenotypes under the association model of a
partition: `p(Y_U) p(Y_D | Y_U, g) p(Y_I | Y_U, Y_D)` (conditions C1–C2). -/
noncomputable def assocLikelihood (γ : κ → TraitPartition ι)
    (ρ : (k : κ) → PartitionDensities (γ k) α Γ) (y : ι → α) (g : Γ)
    (k : κ) : ℝ :=
  (ρ k).pU (fun i ↦ y ↑i) * (ρ k).pD (fun i ↦ y ↑i) (fun i ↦ y ↑i) g
    * (ρ k).pI (fun i ↦ y ↑i) (fun i ↦ y ↑i) (fun i ↦ y ↑i)

/-- Likelihood under the global null, factorized along a split:
`p(Y_U) p(Y_D | Y_U) p(Y_I | Y_U, Y_D)`. -/
noncomputable def nullLikelihood (γ : κ → TraitPartition ι)
    (ρ : (k : κ) → PartitionDensities (γ k) α Γ) (y : ι → α) (k : κ) : ℝ :=
  (ρ k).pU (fun i ↦ y ↑i) * (ρ k).pD₀ (fun i ↦ y ↑i) (fun i ↦ y ↑i)
    * (ρ k).pI (fun i ↦ y ↑i) (fun i ↦ y ↑i) (fun i ↦ y ↑i)

/-- The Bayes factor of partition $\gamma_k$ against the global null along the same split:
$$\mathrm{BF}_k = \frac{p(Y_U)\, p(Y_D \mid Y_U, g)\, p(Y_I \mid Y_U, Y_D)}
{p(Y_U)\, p(Y_D \mid Y_U)\, p(Y_I \mid Y_U, Y_D)},$$
the association likelihood over the null likelihood, with $x/0 = 0$. -/
noncomputable def bayesFactor (γ : κ → TraitPartition ι)
    (ρ : (k : κ) → PartitionDensities (γ k) α Γ) (y : ι → α) (g : Γ)
    (k : κ) : ℝ :=
  assocLikelihood γ ρ y g k / nullLikelihood γ ρ y k

/-- The model-averaged Bayes factor $\sum_k w_k\, \mathrm{BF}_k$: the partition Bayes factors
summed with the weights $w_k$, a weighted mean when the weights are nonnegative and sum to
one. -/
noncomputable def averagedBayesFactor (γ : κ → TraitPartition ι)
    (ρ : (k : κ) → PartitionDensities (γ k) α Γ) (y : ι → α) (g : Γ)
    (w : κ → ℝ) : ℝ :=
  ∑ k, w k * bayesFactor γ ρ y g k

/-- The likelihood of the mixture alternative, $\sum_k w_k\, p(Y \mid g, \gamma_k)$: the
partition association likelihoods summed with the weights $w_k$, a weighted mean when the
weights are nonnegative and sum to one. -/
noncomputable def mixtureLikelihood (γ : κ → TraitPartition ι)
    (ρ : (k : κ) → PartitionDensities (γ k) α Γ) (y : ι → α) (g : Γ)
    (w : κ → ℝ) : ℝ :=
  ∑ k, w k * assocLikelihood γ ρ y g k

/-- The posterior weight of the global null,
$$\frac{\pi_0 L_0}{\pi_0 L_0 + \pi_1 L_1},$$
with $x/0 = 0$. It is the posterior probability of the null when $\pi_0, \pi_1$ are the
prior probabilities of the null and the alternative and $L_0, L_1 \ge 0$ their likelihoods,
with a positive denominator. -/
noncomputable def posteriorNull (π₀ π₁ L₀ L₁ : ℝ) : ℝ :=
  π₀ * L₀ / (π₀ * L₀ + π₁ * L₁)

/-- The posterior weight of the mixture alternative,
$$\frac{\pi_1 L_1}{\pi_0 L_0 + \pi_1 L_1},$$
with $x/0 = 0$. It is the posterior probability of the alternative under the same conditions
as for the null. -/
noncomputable def posteriorAlt (π₀ π₁ L₀ L₁ : ℝ) : ℝ :=
  π₁ * L₁ / (π₀ * L₀ + π₁ * L₁)

/-- Posterior over all partitions, null (`none`) included, from the null prior
and likelihood and the non-null prior weights (`π₁ * w`) and association
likelihoods, normalized by `π₀ * L₀ + π₁ * ∑ w * L`. -/
noncomputable def fullPosterior (π₀ π₁ L₀ : ℝ) (w L : κ → ℝ) : Option κ → ℝ
  | none => posteriorNull π₀ π₁ L₀ (∑ k, w k * L k)
  | some k => π₁ * (w k * L k) / (π₀ * L₀ + π₁ * ∑ k, w k * L k)

/-- The marginal mass that trait $j$ is unassociated,
$$q(\gamma_0) + \sum_{k : j \in U_k} q(\gamma_k),$$
the mass of the null (which puts every trait in $U$) plus that of the non-null partitions
with $j \in U$. It is a marginal posterior probability when $q$ is a posterior on the
partitions. -/
noncomputable def marginalUnassoc (γ : κ → TraitPartition ι) (q : Option κ → ℝ)
    (j : ι) : ℝ :=
  q none + ∑ k ∈ Finset.univ.filter (fun k ↦ j ∈ (γ k).U), q (some k)

/-- The marginal mass $\sum_{k : j \in D_k} q(\gamma_k)$ that trait $j$ is directly associated,
over the non-null partitions with $j \in D$. It is a marginal posterior probability when $q$
is a posterior on the partitions. -/
noncomputable def marginalDirect (γ : κ → TraitPartition ι) (q : Option κ → ℝ)
    (j : ι) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k ↦ j ∈ (γ k).D), q (some k)

/-- The marginal mass $\sum_{k : j \in I_k} q(\gamma_k)$ that trait $j$ is indirectly
associated, over the non-null partitions with $j \in I$. It is a marginal posterior
probability when $q$ is a posterior on the partitions. -/
noncomputable def marginalIndirect (γ : κ → TraitPartition ι)
    (q : Option κ → ℝ) (j : ι) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k ↦ j ∈ (γ k).I), q (some k)

/-- **Partitions are conditional tests, with model averaging** (Stephens 2013,
conditions C1–C2 and Eqs (1), (2), (5)–(9)). For every non-null partition, the Bayes
factor against the global null equals the conditional Bayes factor for `Y_D`
given `Y_U`; the mixture likelihood ratio is the weight-averaged Bayes factor;
the posterior odds are the prior odds times that average; and the per-trait
marginal posteriors over `U`, `D` and `I` under the full posterior on `γ` (null
included) sum to one.

The family of partitions is finite and every partition in it is non-null ($D \ne \emptyset$).
At the observed data, for each partition, $p(Y_U) > 0$, $p(Y_D \mid Y_U) > 0$,
$p(Y_I \mid Y_U, Y_D) > 0$ and $p(Y_D \mid Y_U, g) \ge 0$; the null likelihood takes the same
value $L_0$ along every split; the weights $w_k$ are nonnegative and sum to one; and the
priors satisfy $\pi_0, \pi_1 > 0$ and $\pi_0 + \pi_1 = 1$.

Source: M. Stephens, "A unified framework for association analysis with multiple
related phenotypes", PLoS ONE 8(7) (2013) e65245, conditions C1–C2 and Eqs (1), (2),
(5)–(9), `https://doi.org/10.1371/journal.pone.0065245`; correction, PLoS ONE 14(3) (2019)
e0213951. -/
public theorem_wanted partitionBayesFactor_conditional_averaged_marginals
    (γ : κ → TraitPartition ι) (ρ : (k : κ) → PartitionDensities (γ k) α Γ)
    (y : ι → α) (g : Γ) (w : κ → ℝ) (π₀ π₁ L₀ : ℝ)
    (hNonNull : ∀ k, (γ k).D ≠ ∅)
    (hU : ∀ k, 0 < (ρ k).pU (fun i ↦ y ↑i))
    (hD : ∀ k, 0 ≤ (ρ k).pD (fun i ↦ y ↑i) (fun i ↦ y ↑i) g)
    (hD₀ : ∀ k, 0 < (ρ k).pD₀ (fun i ↦ y ↑i) (fun i ↦ y ↑i))
    (hI : ∀ k, 0 < (ρ k).pI (fun i ↦ y ↑i) (fun i ↦ y ↑i) (fun i ↦ y ↑i))
    (hw : ∀ k, 0 ≤ w k) (hwnorm : ∑ k, w k = 1)
    (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁) (hπsum : π₀ + π₁ = 1)
    (hnull : ∀ k, nullLikelihood γ ρ y k = L₀) :
    (∀ k, bayesFactor γ ρ y g k
      = (ρ k).pD (fun i ↦ y ↑i) (fun i ↦ y ↑i) g
        / (ρ k).pD₀ (fun i ↦ y ↑i) (fun i ↦ y ↑i))
      ∧ mixtureLikelihood γ ρ y g w / L₀ = averagedBayesFactor γ ρ y g w
      ∧ posteriorAlt π₀ π₁ L₀ (mixtureLikelihood γ ρ y g w)
        / posteriorNull π₀ π₁ L₀ (mixtureLikelihood γ ρ y g w)
        = (π₁ / π₀) * (mixtureLikelihood γ ρ y g w / L₀)
      ∧ ∀ j, marginalUnassoc γ
          (fullPosterior π₀ π₁ L₀ w (fun k ↦ assocLikelihood γ ρ y g k)) j
        + marginalDirect γ
          (fullPosterior π₀ π₁ L₀ w (fun k ↦ assocLikelihood γ ρ y g k)) j
        + marginalIndirect γ
          (fullPosterior π₀ π₁ L₀ w (fun k ↦ assocLikelihood γ ρ y g k)) j = 1

end WantedExt.Biology.PhenotypePartitionBayesFactorWanted
