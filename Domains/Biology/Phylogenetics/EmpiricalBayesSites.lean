/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.SiteModelLRT

/-!
# Empirical Bayes identification of positively selected sites

Álvarez-Carretero, Kapli and Yang (2023) explain how CODEML identifies the codon sites of an
alignment under positive selection once a likelihood ratio test of the site models
(`Domains.Biology.Phylogenetics.SiteModelLRT`) has favoured a model with a class of sites with
`ω > 1` (M2a or M8). A site model has `K` classes with proportions `p_k` and ratios `ω_k`, and the
site likelihood `f(x_h) = ∑ k, p_k f(x_h | ω_k)` of the leaf codons `x_h` of site `h`.

* **Naive empirical Bayes (NEB)** (Nielsen and Yang 1998): by Bayes' theorem, with the class
  proportions as prior probabilities, the posterior probability that site `h` is from class `k`
  is `p_k f(x_h | ω_k) / f(x_h)` (`nebPosterior`), evaluated at the maximum-likelihood estimates
  of the parameters (`IsSiteModelMLE`); the posterior probability of positive selection is the
  sum over the classes with `ω_k > 1` (`nebSelectedProb`).
* **Bayes empirical Bayes (BEB)** (Yang, Wong and Nielsen 2005): the guide describes it as an
  improvement over NEB that accommodates the uncertainties in the maximum-likelihood estimates, and
  reports for each site the posterior probability `Pr(ω > 1)`, the posterior mean of `ω` and its
  standard deviation. Here a finite grid of parameter vectors `θ_g` of the `ω` distribution with
  prior weights `π_g` stands for the discretized prior; given the alignment `X`, grid point `g` has
  posterior weight `π_g L_g / ∑ g', π_g' L_g'` (`bebWeight`), with `L_g = ∏ h, f(x_h)` the
  likelihood of the alignment at `θ_g` (`alignLik`), the other parameters held at given values.
  The site's posterior probabilities average the NEB ones over the grid with these weights
  (`bebPosterior`, `bebSelectedProb`, `bebMeanOmega`, `bebSDOmega`).
* **Identification** follows the test: a site is identified at a level `a` and a cutoff `c` when
  the likelihood ratio test at level `a` rejects the null site model and the site's BEB
  posterior probability of `ω > 1` exceeds `c` (`IsIdentifiedSite`). The test fits each model
  separately over its own parameters, the branch lengths, `κ` and, when they are estimated, the
  codon frequencies, with the tree topology, the codon words and the amino acids given, among the
  fits under which every site has positive likelihood (`IsJointFit`, `jointMaxLogLik`), and
  rejects when `2(ℓ₁ - ℓ₀)` exceeds the upper critical value of the chi-square law whose degrees
  of freedom are the difference of the numbers of free parameters (`JointLRTRejects`): the
  difference of the numbers of parameters of the models' `ω` distributions, as the two fits share
  the other parameters. The supremum of an empty set,
  or of a set unbounded above, is read as `0`, a negative difference of the numbers of free
  parameters as `0`, and the critical value at a level outside `(0, 1)` as `0`.

## Main definitions

* `nebPosterior`, `nebSelectedProb`, `IsJointFit`, `IsSiteModelMLE`: NEB and the
  maximum-likelihood estimates.
* `alignLik`, `bebWeight`, `bebPosterior`, `bebSelectedProb`, `bebMeanOmega`, `bebSDOmega`: BEB.
* `jointMaxLogLik`, `JointLRTRejects`, `IsIdentifiedSite`: identification after the likelihood
  ratio test.

## Main results

* `sum_nebPosterior`, `nebPosterior_mem_Icc`, `nebSelectedProb_mem_Icc`: the NEB posterior class
  probabilities of a site with positive likelihood sum to `1`, and lie in `[0, 1]` for admissible
  models.
* `nebSelectedProb_eq_zero`: a parameter vector with no class of positively selected sites gives
  every site NEB posterior probability `0` of `ω > 1`.
* `sum_bebWeight`, `sum_bebPosterior`, `bebSelectedProb_mem_Icc`: the BEB weights and the BEB
  posterior class probabilities of a site sum to `1`, and the BEB posterior probability of
  `ω > 1` lies in `[0, 1]`.
* `bebPosterior_single`, `bebSelectedProb_single`, `bebMeanOmega_single`: with a prior that puts
  all its weight on one grid point, BEB gives the NEB values at that point.

## Implementation notes

* **The BEB average.** The guide describes BEB only in words and does not give its formulas; the
  grid, the prior weights and the averages over the grid are introduced here, for the method the
  guide describes. The grid points need not lie in the model's parameter set, and the prior
  weights need not sum to `1`; the theorems assume what they need.
* **Values for any inputs.** The NEB and BEB definitions take any real proportions, prior weights
  and grid points, and are named for their readings as posterior probabilities, means and
  standard deviations, which they are under the hypotheses of the theorems.
* **Fixed parameters.** BEB averages over the parameters of the `ω` distribution only; the codon
  model data `D` (the tree with its branch lengths, the codon frequencies and `κ`) are given.
* **Maximum-likelihood estimates.** `IsSiteModelMLE` and `jointMaxLogLik` maximize over the joint
  fits (`IsJointFit`): the branch lengths, `κ`, the parameters of the `ω` distribution and, when
  `estimateFreq` is `true`, the codon frequencies, with the tree topology, the codon words and the
  amino acids given, and the codon frequencies too when `estimateFreq` is `false`, among the
  parameters under which every site has positive likelihood. The guide's protocol uses observed
  codon frequencies; its control-file variable `estFreq` chooses between the two. A site of
  likelihood `0` has log-likelihood `-∞`, whereas the real logarithm of the site models reads
  `log 0` as `0`. The test of `SiteModelLRT`, `LRTRejects`, fits both models at the same branch
  lengths and `κ`; `JointLRTRejects` fits each model separately, as the guide's test does.
* **The cutoff.** The guide lists the sites with posterior probability above `50%` in its site
  model example and above `95%` or `99%` in its branch-site example; `IsIdentifiedSite` takes the
  cutoff `c` as a parameter.

## References

* S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
  Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041,
  doi:10.1093/molbev/msad041, PMC10127084: section "Detection of Adaptive Molecular Evolution
  Under Models of Codon Substitution", and Protocol, "Site Models With Heterogeneous ω Across
  Sites" and "Branch-site Model With Heterogeneous ω Across Branches and Sites".
* R. Nielsen and Z. Yang, *Likelihood models for detecting positively selected amino acid sites
  and applications to the HIV-1 envelope gene*, Genetics 148 (1998), 929–936 (cited by the guide
  for NEB).
* Z. Yang, W. S. W. Wong and R. Nielsen, *Bayes empirical Bayes inference of amino acid sites
  under positive selection*, Mol. Biol. Evol. 22 (2005), 1107–1118 (cited by the guide for BEB).
-/

@[expose] public section

noncomputable section

open Finset Real
open MathlibExt.Biology.Phylogenetics.CodonModel Cslib.Bioinformatics.Phylogenetics
open MathlibExt.Probability.Statistics.NestedMixtureLRT (mixtureLik)
open Domains.Biology.Phylogenetics.SiteModelLRT

namespace Domains.Biology.Phylogenetics.EmpiricalBayesSites

variable {Lf ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-! ### Naive empirical Bayes -/

/-- **Naive empirical Bayes posterior class probability.** For a site model $M$ with class
proportions $p_k$ and ratios $\omega_k$ at the parameters $\theta$, codon model data $D$ and the
leaf codons $x$ of one site, the value for class $k$ is

$$\Pr(k \mid x) = \frac{p_k f(x \mid \omega_k)}{\sum_{j=1}^{K} p_j f(x \mid \omega_j)},$$

with $f(x \mid \omega)$ the codon site likelihood under the ratio $\omega$ and $a/0$ read as $0$.
It is named for its reading as the posterior probability that the site is from class $k$; the
proportions $p_k$ are any real numbers.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", which computes by Bayes' theorem
the posterior probability that each site is from each site class, at the maximum-likelihood
estimates, by the naive empirical Bayes method of Nielsen and Yang (1998). -/
def nebPosterior (M : SiteModel) (D : CodonModelData Lf ι α) (θ : Fin M.dim → ℝ) (x : Lf → ι)
    (k : Fin M.K) : ℝ :=
  M.prop θ k * D.siteLik (M.omega θ k) x / M.siteLik D θ x

/-- **Naive empirical Bayes posterior probability of positive selection.** For a site model $M$
with class proportions $p_k$ and ratios $\omega_k$ at the parameters $\theta$, codon model data
$D$ and the leaf codons $x$ of one site, the sum of
$\Pr(k \mid x) = p_k f(x \mid \omega_k) / \sum_j p_j f(x \mid \omega_j)$ over the classes $k$
with $\omega_k > 1$, with $f(x \mid \omega)$ the codon site likelihood under the ratio $\omega$
and $a/0$ read as $0$. It is named for its reading as the posterior probability that the site is
from a class with $\omega_k > 1$; the proportions $p_k$ are any real numbers.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution" (the posterior probability that
each site is from the class of positive selection with $\omega > 1$). -/
def nebSelectedProb (M : SiteModel) (D : CodonModelData Lf ι α) (θ : Fin M.dim → ℝ)
    (x : Lf → ι) : ℝ :=
  ∑ k ∈ univ.filter (fun k => 1 < M.omega θ k), nebPosterior M D θ x k

-- The leaf-labelled topology of a tree with branch lengths, with the lengths erased.
def treeShape : BranchLengthTree Lf → BranchLengthTree Lf
  | .leaf l => .leaf l
  | .node _ l _ r => .node 0 (treeShape l) 0 (treeShape r)

/-- **Joint fit of a site model.** For a site model $M$, codon model data $D$, a choice whether
the codon frequencies are estimated and an alignment $X$ of $n$ codon sites, codon model data $D'$
and parameters $\theta'$ are a joint fit when $D'$ is admissible and has the tree topology, codon
words and amino acids of $D$, and the codon frequencies of $D$ unless they are estimated,
$\theta'$ is in the parameter set of $M$, and every site has positive likelihood under them: the
branch lengths, $\kappa$, $\theta'$ and, when they are estimated, the codon frequencies are free.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "The Control
File", "Substitution Model" ("the variable estFreq specifies the use of observed codon
frequencies from the data or estimation by maximum likelihood"), and its description of the
control file of Figure 2, which "Site Models With Heterogeneous ω Across Sites" reuses ("observed
codon frequencies used as estimates"). -/
def IsJointFit (M : SiteModel) (D : CodonModelData Lf ι α) (estimateFreq : Bool) {n : ℕ}
    (X : Fin n → Lf → ι) (D' : CodonModelData Lf ι α) (θ' : Fin M.dim → ℝ) : Prop :=
  D'.IsAdmissible ∧ treeShape D'.tree = treeShape D.tree ∧
    (estimateFreq = false → D'.freq = D.freq) ∧ D'.nuc = D.nuc ∧ D'.aa = D.aa ∧
    θ' ∈ M.space ∧ ∀ h, 0 < M.siteLik D' θ' (X h)

/-- **Maximum-likelihood estimate of a site model.** For a site model $M$, a choice whether the
codon frequencies are estimated and an alignment $X$ of $n$ codon sites, the codon model data $D$
and the parameters $\theta$ are a maximum-likelihood estimate when $D$ is admissible, $\theta$ is
in the parameter set of $M$, every site has positive likelihood under them, and
$\ell(D', \theta') \le \ell(D, \theta)$ for the log-likelihood $\ell$ of $M$ at every admissible
$D'$ with the tree topology, codon words and amino acids of $D$, and the codon frequencies of $D$
unless they are estimated, and every $\theta'$ in the parameter set under which every site has
positive likelihood: the branch lengths, $\kappa$, $\theta$ and, when they are estimated, the
codon frequencies are fitted.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution" (the maximum-likelihood
estimates of the parameters in the model, at which the naive empirical Bayes method computes its
posterior probabilities), and Protocol, "The Control File", "Substitution Model" ("the
variable estFreq specifies the use of observed codon frequencies from the data or estimation by
maximum likelihood"). -/
def IsSiteModelMLE (M : SiteModel) (D : CodonModelData Lf ι α) (estimateFreq : Bool) {n : ℕ}
    (X : Fin n → Lf → ι) (θ : Fin M.dim → ℝ) : Prop :=
  IsJointFit M D estimateFreq X D θ ∧
    ∀ (D' : CodonModelData Lf ι α) (θ' : Fin M.dim → ℝ), IsJointFit M D estimateFreq X D' θ' →
      M.logLik D' θ' X ≤ M.logLik D θ X

theorem siteLik_eq_sum (M : SiteModel) (D : CodonModelData Lf ι α) (θ : Fin M.dim → ℝ)
    (x : Lf → ι) : M.siteLik D θ x = ∑ k, M.prop θ k * D.siteLik (M.omega θ k) x := rfl

/-- **The posterior class probabilities of a site sum to 1.** For a site model $M$ with class
proportions $p_k$ and ratios $\omega_k$ at the parameters $\theta$, codon model data $D$ and leaf
codons $x$ with nonzero site likelihood $f(x) = \sum_j p_j f(x \mid \omega_j) \ne 0$, the values
$\Pr(k \mid x) = p_k f(x \mid \omega_k) / f(x)$ sum to $1$ over the classes $k$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", for the posterior probabilities;
derived here. -/
theorem sum_nebPosterior (M : SiteModel) (D : CodonModelData Lf ι α) (θ : Fin M.dim → ℝ)
    (x : Lf → ι) (hx : M.siteLik D θ x ≠ 0) : ∑ k, nebPosterior M D θ x k = 1 := by
  simp only [nebPosterior]
  rw [← sum_div, ← siteLik_eq_sum, div_self hx]

-- The terms of an admissible site likelihood are nonnegative.
private theorem term_nonneg {M : SiteModel} (hM : M.IsAdmissible) {D : CodonModelData Lf ι α}
    (hD : D.IsAdmissible) {θ : Fin M.dim → ℝ} (hθ : θ ∈ M.space) (x : Lf → ι) (k : Fin M.K) :
    0 ≤ M.prop θ k * D.siteLik (M.omega θ k) x :=
  mul_nonneg ((hM θ hθ).1 k) (D.siteLik_mem_Icc hD ((hM θ hθ).2.2 k) x).1

-- A sum of NEB posteriors over a set of classes of an admissible model lies in `[0, 1]`.
private theorem sum_nebPosterior_mem_Icc {M : SiteModel} (hM : M.IsAdmissible)
    {D : CodonModelData Lf ι α} (hD : D.IsAdmissible) {θ : Fin M.dim → ℝ} (hθ : θ ∈ M.space)
    (x : Lf → ι) (s : Finset (Fin M.K)) :
    ∑ k ∈ s, nebPosterior M D θ x k ∈ Set.Icc (0 : ℝ) 1 := by
  have hS : 0 ≤ M.siteLik D θ x := (M.siteLik_mem_Icc hM hD hθ x).1
  simp only [nebPosterior]
  rw [← sum_div]
  refine ⟨div_nonneg (sum_nonneg fun k _ => term_nonneg hM hD hθ x k) hS, ?_⟩
  rcases hS.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · rw [div_le_one hpos, siteLik_eq_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ s)
      fun k _ _ => term_nonneg hM hD hθ x k

/-- **Posterior class probabilities are probabilities.** For an admissible site model $M$ with
class proportions $p_k$ and ratios $\omega_k$, admissible codon model data $D$, parameters
$\theta$ in the parameter set of $M$ and leaf codons $x$,
$0 \le p_k f(x \mid \omega_k) / \sum_j p_j f(x \mid \omega_j) \le 1$ for every class $k$, with
$a/0$ read as $0$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", for the posterior probabilities;
derived here. -/
theorem nebPosterior_mem_Icc {M : SiteModel} (hM : M.IsAdmissible) {D : CodonModelData Lf ι α}
    (hD : D.IsAdmissible) {θ : Fin M.dim → ℝ} (hθ : θ ∈ M.space) (x : Lf → ι) (k : Fin M.K) :
    nebPosterior M D θ x k ∈ Set.Icc (0 : ℝ) 1 := by
  simpa using sum_nebPosterior_mem_Icc hM hD hθ x {k}

/-- **The posterior probability of positive selection is a probability.** For an admissible site
model $M$ with class proportions $p_k$ and ratios $\omega_k$, admissible codon model data $D$,
parameters $\theta$ in the parameter set of $M$ and leaf codons $x$, the sum of
$p_k f(x \mid \omega_k) / \sum_j p_j f(x \mid \omega_j)$ over the classes $k$ with
$\omega_k > 1$ lies in $[0, 1]$, with $a/0$ read as $0$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", for the posterior probability;
derived here. -/
theorem nebSelectedProb_mem_Icc {M : SiteModel} (hM : M.IsAdmissible)
    {D : CodonModelData Lf ι α} (hD : D.IsAdmissible) {θ : Fin M.dim → ℝ} (hθ : θ ∈ M.space)
    (x : Lf → ι) : nebSelectedProb M D θ x ∈ Set.Icc (0 : ℝ) 1 :=
  sum_nebPosterior_mem_Icc hM hD hθ x _

/-- **Without a positively selected class no site is selected.** For an admissible site model
$M$ with class proportions $p_k$ and ratios $\omega_k$ and parameters $\theta$ in its parameter
set with no class of positive proportion $p_k > 0$ and ratio $\omega_k > 1$, the sum of
$p_k f(x \mid \omega_k) / \sum_j p_j f(x \mid \omega_j)$ over the classes $k$ with
$\omega_k > 1$ is $0$, for all codon model data $D$ and leaf codons $x$, with $a/0$ read as
$0$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", for the posterior probability;
derived here. -/
theorem nebSelectedProb_eq_zero {M : SiteModel} (hM : M.IsAdmissible) {θ : Fin M.dim → ℝ}
    (hθ : θ ∈ M.space) (hsel : ¬M.HasPositiveSelection θ) (D : CodonModelData Lf ι α)
    (x : Lf → ι) : nebSelectedProb M D θ x = 0 := by
  refine sum_eq_zero fun k hk => ?_
  have hω : 1 < M.omega θ k := (mem_filter.1 hk).2
  have hp : M.prop θ k = 0 :=
    le_antisymm (not_lt.1 fun h => hsel ⟨k, h, hω⟩) ((hM θ hθ).1 k)
  simp [nebPosterior, hp]

/-! ### Bayes empirical Bayes -/

/-- **Likelihood of an alignment under a site model.** For a site model $M$ at the parameters
$\theta$, codon model data $D$ and an alignment $X$ of $n$ codon sites with leaf codons $x_h$,
$L = \prod_{h} f(x_h)$, the product of the site likelihoods.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites" (the likelihood of the site models, whose logarithm CODEML
reports). -/
def alignLik (M : SiteModel) (D : CodonModelData Lf ι α) (θ : Fin M.dim → ℝ) {n : ℕ}
    (X : Fin n → Lf → ι) : ℝ :=
  ∏ h, M.siteLik D θ (X h)

/-- **Posterior weight of a grid point.** For a site model $M$, codon model data $D$, a finite
grid of parameter vectors $\theta_g$ of $M$ with prior weights $\pi_g$ and an alignment $X$, the
posterior weight of the grid point $g$ is

$$w_g = \frac{\pi_g L_g}{\sum_{g'} \pi_{g'} L_{g'}},$$

with $L_g$ the likelihood of the alignment at $\theta_g$ and $a/0$ read as $0$. The prior
weights $\pi_g$ are any real numbers and the grid points any parameter vectors.

Source: introduced here, for the Bayes empirical Bayes method, which S. Álvarez-Carretero,
P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect Positive Selection",
Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of Adaptive Molecular
Evolution Under Models of Codon Substitution", credit to Yang, Wong and Nielsen (2005) and describe
as accommodating the uncertainties in the maximum-likelihood estimates. -/
def bebWeight (M : SiteModel) (D : CodonModelData Lf ι α) {G : Type*} [Fintype G]
    (pt : G → Fin M.dim → ℝ) (prior : G → ℝ) {n : ℕ} (X : Fin n → Lf → ι) (g : G) : ℝ :=
  prior g * alignLik M D (pt g) X / ∑ g', prior g' * alignLik M D (pt g') X

/-- **Bayes empirical Bayes posterior class probability.** For a site model $M$, codon model data
$D$, a finite grid of parameter vectors $\theta_g$ with prior weights $\pi_g$ and an alignment
$X$, the value for site $h$ and class $k$ is $\sum_g w_g \Pr_{\theta_g}(k \mid x_h)$: the naive
empirical Bayes values $\Pr_{\theta_g}(k \mid x_h)$ at the grid points averaged with the weights
$w_g = \pi_g L_g / \sum_{g'} \pi_{g'} L_{g'}$, with $L_g$ the likelihood of the alignment at
$\theta_g$ and $a/0$ read as $0$. It is named for its reading as the posterior probability that
site $h$ is from class $k$; the prior weights $\pi_g$ are any real numbers and the grid points any
parameter vectors.

Source: introduced here, for the Bayes empirical Bayes method, which S. Álvarez-Carretero,
P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect Positive Selection",
Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of Adaptive Molecular
Evolution Under Models of Codon Substitution", credit to Yang, Wong and Nielsen (2005) and describe
as accommodating the uncertainties in the maximum-likelihood estimates, and Protocol, "Site Models
With Heterogeneous ω Across Sites", which uses it to calculate the posterior probability of each
site coming from the different site classes. -/
def bebPosterior (M : SiteModel) (D : CodonModelData Lf ι α) {G : Type*} [Fintype G]
    (pt : G → Fin M.dim → ℝ) (prior : G → ℝ) {n : ℕ} (X : Fin n → Lf → ι) (h : Fin n)
    (k : Fin M.K) : ℝ :=
  ∑ g, bebWeight M D pt prior X g * nebPosterior M D (pt g) (X h) k

/-- **Bayes empirical Bayes posterior probability of positive selection.** For a site model $M$,
codon model data $D$, a finite grid of parameter vectors $\theta_g$ with prior weights $\pi_g$ and
an alignment $X$, the value $\Pr(\omega > 1 \mid X)$ at site $h$ is
$\sum_g w_g \Pr_{\theta_g}(\omega > 1 \mid x_h)$: the sums $\Pr_{\theta_g}(\omega > 1 \mid x_h)$
of the naive empirical Bayes values $\Pr_{\theta_g}(k \mid x_h)$ over the classes $k$ with
$\omega_k(\theta_g) > 1$ at the grid points, averaged with the weights
$w_g = \pi_g L_g / \sum_{g'} \pi_{g'} L_{g'}$, with $L_g$ the likelihood of the alignment at
$\theta_g$ and $a/0$ read as $0$. It is named for its reading as the posterior probability that
site $h$ is from a class with $\omega > 1$; the prior weights $\pi_g$ are any real numbers and the
grid points any parameter vectors.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites", which reports for each site under M2a and M8 the Bayes empirical
Bayes posterior probability Pr(w > 1) of coming from the positive-selection class; the average
over a grid is introduced here. -/
def bebSelectedProb (M : SiteModel) (D : CodonModelData Lf ι α) {G : Type*} [Fintype G]
    (pt : G → Fin M.dim → ℝ) (prior : G → ℝ) {n : ℕ} (X : Fin n → Lf → ι) (h : Fin n) : ℝ :=
  ∑ g, bebWeight M D pt prior X g * nebSelectedProb M D (pt g) (X h)

/-- **Bayes empirical Bayes posterior mean of ω at a site.** For a site model $M$, codon model
data $D$, a finite grid of parameter vectors $\theta_g$ with prior weights $\pi_g$ and an alignment
$X$, the value at site $h$ is
$m = \sum_g w_g \sum_k \Pr_{\theta_g}(k \mid x_h)\,\omega_k(\theta_g)$, with
$\omega_k(\theta_g)$ the ratio of class $k$ at $\theta_g$, $\Pr_{\theta_g}(k \mid x_h)$ the naive
empirical Bayes values and $w_g = \pi_g L_g / \sum_{g'} \pi_{g'} L_{g'}$, with $L_g$ the likelihood
of the alignment at $\theta_g$ and $a/0$ read as $0$. It is named for its reading as the posterior
mean of $\omega$ at the site; the prior weights $\pi_g$ are any real numbers and the grid points
any parameter vectors.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites", which reports for each site the posterior mean of $\omega$; the
average over a grid is introduced here. -/
def bebMeanOmega (M : SiteModel) (D : CodonModelData Lf ι α) {G : Type*} [Fintype G]
    (pt : G → Fin M.dim → ℝ) (prior : G → ℝ) {n : ℕ} (X : Fin n → Lf → ι) (h : Fin n) : ℝ :=
  ∑ g, bebWeight M D pt prior X g *
    ∑ k, nebPosterior M D (pt g) (X h) k * M.omega (pt g) k

/-- **Bayes empirical Bayes posterior standard deviation of ω at a site.** For a site model $M$,
codon model data $D$, a finite grid of parameter vectors $\theta_g$ with prior weights $\pi_g$ and
an alignment $X$, the value at site $h$ is

$$\Bigl(\sum_g w_g \sum_k \Pr_{\theta_g}(k \mid x_h)\,
  \bigl(\omega_k(\theta_g) - m\bigr)^2\Bigr)^{1/2},$$

with $m$ the Bayes empirical Bayes posterior mean of $\omega$ at the site, $\omega_k(\theta_g)$
the ratio of class $k$ at $\theta_g$, $\Pr_{\theta_g}(k \mid x_h)$ the naive empirical Bayes
values, $w_g = \pi_g L_g / \sum_{g'} \pi_{g'} L_{g'}$ with $L_g$ the likelihood of the alignment
at $\theta_g$, $a/0$ read as $0$ and the square root of a negative number read as $0$. It is named
for its reading as the posterior standard deviation of $\omega$ at the site; the prior weights
$\pi_g$ are any real numbers and the grid points any parameter vectors.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites", which reports for each site the standard deviation of the
posterior distribution of $\omega$; the average over a grid is introduced here. -/
def bebSDOmega (M : SiteModel) (D : CodonModelData Lf ι α) {G : Type*} [Fintype G]
    (pt : G → Fin M.dim → ℝ) (prior : G → ℝ) {n : ℕ} (X : Fin n → Lf → ι) (h : Fin n) : ℝ :=
  Real.sqrt (∑ g, bebWeight M D pt prior X g * ∑ k, nebPosterior M D (pt g) (X h) k *
    (M.omega (pt g) k - bebMeanOmega M D pt prior X h) ^ 2)

section Grid

variable {G : Type*} [Fintype G]

/-- **The posterior weights of the grid sum to 1.** For a site model $M$, codon model data $D$, a
finite grid of parameter vectors $\theta_g$ with prior weights $\pi_g$ and an alignment $X$ with
$\sum_g \pi_g L_g \ne 0$, where $L_g$ is the likelihood of the alignment at $\theta_g$, the
weights $w_g = \pi_g L_g / \sum_{g'} \pi_{g'} L_{g'}$ sum to $1$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", for the Bayes empirical Bayes
method; derived here. -/
theorem sum_bebWeight (M : SiteModel) (D : CodonModelData Lf ι α) (pt : G → Fin M.dim → ℝ)
    (prior : G → ℝ) {n : ℕ} (X : Fin n → Lf → ι)
    (hZ : ∑ g, prior g * alignLik M D (pt g) X ≠ 0) : ∑ g, bebWeight M D pt prior X g = 1 := by
  simp only [bebWeight]
  rw [← sum_div, div_self hZ]

-- A grid point of nonzero posterior weight gives every site nonzero likelihood.
private theorem siteLik_ne_zero_of_bebWeight_ne_zero {M : SiteModel} {D : CodonModelData Lf ι α}
    {pt : G → Fin M.dim → ℝ} {prior : G → ℝ} {n : ℕ} {X : Fin n → Lf → ι} {g : G}
    (hg : bebWeight M D pt prior X g ≠ 0) (h : Fin n) : M.siteLik D (pt g) (X h) ≠ 0 := by
  intro h0
  apply hg
  have : alignLik M D (pt g) X = 0 := prod_eq_zero (mem_univ h) h0
  simp [bebWeight, this]

/-- **The Bayes empirical Bayes posterior class probabilities of a site sum to 1.** For a site
model $M$, codon model data $D$, a finite grid of parameter vectors $\theta_g$ with prior weights
$\pi_g$ and an alignment $X$ with $\sum_g \pi_g L_g \ne 0$, where $L_g$ is the likelihood of the
alignment at $\theta_g$, the averages $\sum_g w_g \Pr_{\theta_g}(k \mid x_h)$ sum to $1$ over the
classes $k$ at every site $h$, with $w_g = \pi_g L_g / \sum_{g'} \pi_{g'} L_{g'}$,
$\Pr_{\theta_g}(k \mid x_h) = p_k f(x_h \mid \omega_k) / \sum_j p_j f(x_h \mid \omega_j)$ at the
proportions $p_k$ and ratios $\omega_k$ of $\theta_g$, and $a/0$ read as $0$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites", for the Bayes empirical Bayes posterior probabilities; derived
here. -/
theorem sum_bebPosterior (M : SiteModel) (D : CodonModelData Lf ι α) (pt : G → Fin M.dim → ℝ)
    (prior : G → ℝ) {n : ℕ} (X : Fin n → Lf → ι)
    (hZ : ∑ g, prior g * alignLik M D (pt g) X ≠ 0) (h : Fin n) :
    ∑ k, bebPosterior M D pt prior X h k = 1 := by
  simp only [bebPosterior]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [← sum_bebWeight M D pt prior X hZ]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : bebWeight M D pt prior X g = 0
  · rw [hg, zero_mul]
  · rw [sum_nebPosterior M D (pt g) (X h) (siteLik_ne_zero_of_bebWeight_ne_zero hg h), mul_one]

/-- **The Bayes empirical Bayes posterior probability of positive selection is a probability.**
For an admissible site model $M$, admissible codon model data $D$, a finite grid of parameter
vectors $\theta_g$ in the parameter set of $M$ with nonnegative prior weights $\pi_g$ and an
alignment $X$ with $\sum_g \pi_g L_g \ne 0$, where $L_g$ is the likelihood of the alignment at
$\theta_g$, the average $\sum_g w_g \Pr_{\theta_g}(\omega > 1 \mid x_h)$ lies in $[0, 1]$ at every
site $h$, with $w_g = \pi_g L_g / \sum_{g'} \pi_{g'} L_{g'}$ and
$\Pr_{\theta_g}(\omega > 1 \mid x_h)$ the sum of
$p_k f(x_h \mid \omega_k) / \sum_j p_j f(x_h \mid \omega_j)$ over the classes $k$ with
$\omega_k > 1$ at the proportions $p_k$ and ratios $\omega_k$ of $\theta_g$, and $a/0$ read as
$0$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites", for the posterior probability Pr(w > 1); derived here. -/
theorem bebSelectedProb_mem_Icc {M : SiteModel} (hM : M.IsAdmissible)
    {D : CodonModelData Lf ι α} (hD : D.IsAdmissible) {pt : G → Fin M.dim → ℝ}
    (hpt : ∀ g, pt g ∈ M.space) {prior : G → ℝ} (hprior : ∀ g, 0 ≤ prior g) {n : ℕ}
    {X : Fin n → Lf → ι} (hZ : ∑ g, prior g * alignLik M D (pt g) X ≠ 0) (h : Fin n) :
    bebSelectedProb M D pt prior X h ∈ Set.Icc (0 : ℝ) 1 := by
  have hL : ∀ g, 0 ≤ alignLik M D (pt g) X := fun g =>
    prod_nonneg fun h _ => (M.siteLik_mem_Icc hM hD (hpt g) (X h)).1
  have hZpos : 0 ≤ ∑ g, prior g * alignLik M D (pt g) X :=
    sum_nonneg fun g _ => mul_nonneg (hprior g) (hL g)
  have hw : ∀ g, 0 ≤ bebWeight M D pt prior X g := fun g =>
    div_nonneg (mul_nonneg (hprior g) (hL g)) hZpos
  have hp := fun g => nebSelectedProb_mem_Icc hM hD (hpt g) (X h)
  refine ⟨sum_nonneg fun g _ => mul_nonneg (hw g) (hp g).1, ?_⟩
  calc bebSelectedProb M D pt prior X h ≤ ∑ g, bebWeight M D pt prior X g :=
        sum_le_sum fun g _ => mul_le_of_le_one_right (hw g) (hp g).2
    _ = 1 := sum_bebWeight M D pt prior X hZ

-- With a prior that puts all its weight on `g₀`, the posterior weights are those of a point
-- mass at `g₀`.
private theorem bebWeight_single [DecidableEq G] (M : SiteModel) (D : CodonModelData Lf ι α)
    (pt : G → Fin M.dim → ℝ) {n : ℕ} (X : Fin n → Lf → ι) {g₀ : G} {c : ℝ} (hc : c ≠ 0)
    (hL : alignLik M D (pt g₀) X ≠ 0) (g : G) :
    bebWeight M D pt (Pi.single g₀ c) X g = if g = g₀ then 1 else 0 := by
  have hZ : ∑ g', (Pi.single g₀ c : G → ℝ) g' * alignLik M D (pt g') X =
      c * alignLik M D (pt g₀) X := by
    rw [sum_eq_single g₀ (fun g' _ hg' => by simp [hg'])
      (fun h => absurd (mem_univ g₀) h)]
    simp
  simp only [bebWeight, hZ]
  by_cases hg : g = g₀
  · subst hg
    simp only [Pi.single_eq_same, ↓reduceIte]
    exact div_self (mul_ne_zero hc hL)
  · simp [hg]

/-- **With all prior weight on one point, BEB is NEB: class probabilities.** For a site model
$M$, codon model data $D$, a finite grid of parameter vectors $\theta_g$ and an alignment $X$, if
the prior weights are $c \ne 0$ at the grid point $g_0$ and $0$ elsewhere, and the likelihood of
the alignment at $\theta_{g_0}$ is nonzero, then at every site $h$ and class $k$ the average
$\sum_g w_g \Pr_{\theta_g}(k \mid x_h)$, with $w_g = \pi_g L_g / \sum_{g'} \pi_{g'} L_{g'}$ for
the likelihoods $L_g$ of the alignment, is $\Pr_{\theta_{g_0}}(k \mid x_h)$, the naive empirical
Bayes value $p_k f(x_h \mid \omega_k) / \sum_j p_j f(x_h \mid \omega_j)$ at $\theta_{g_0}$, with
$a/0$ read as $0$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", which describes the Bayes
empirical Bayes method as an improvement over the naive empirical Bayes method; derived here. -/
theorem bebPosterior_single [DecidableEq G] (M : SiteModel) (D : CodonModelData Lf ι α)
    (pt : G → Fin M.dim → ℝ) {n : ℕ} (X : Fin n → Lf → ι) {g₀ : G} {c : ℝ} (hc : c ≠ 0)
    (hL : alignLik M D (pt g₀) X ≠ 0) (h : Fin n) (k : Fin M.K) :
    bebPosterior M D pt (Pi.single g₀ c) X h k = nebPosterior M D (pt g₀) (X h) k := by
  simp [bebPosterior, bebWeight_single M D pt X hc hL]

/-- **With all prior weight on one point, BEB is NEB: positive selection.** For a site model $M$,
codon model data $D$, a finite grid of parameter vectors $\theta_g$ and an alignment $X$, if the
prior weights are $c \ne 0$ at the grid point $g_0$ and $0$ elsewhere, and the likelihood of the
alignment at $\theta_{g_0}$ is nonzero, then at every site $h$ the average
$\sum_g w_g \Pr_{\theta_g}(\omega > 1 \mid x_h)$, with $w_g = \pi_g L_g / \sum_{g'} \pi_{g'} L_{g'}$
for the likelihoods $L_g$ of the alignment, is $\Pr_{\theta_{g_0}}(\omega > 1 \mid x_h)$, the sum
of the naive empirical Bayes values $p_k f(x_h \mid \omega_k) / \sum_j p_j f(x_h \mid \omega_j)$
at $\theta_{g_0}$ over the classes $k$ with $\omega_k > 1$, with $a/0$ read as $0$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", which describes the Bayes
empirical Bayes method as an improvement over the naive empirical Bayes method; derived here. -/
theorem bebSelectedProb_single [DecidableEq G] (M : SiteModel) (D : CodonModelData Lf ι α)
    (pt : G → Fin M.dim → ℝ) {n : ℕ} (X : Fin n → Lf → ι) {g₀ : G} {c : ℝ} (hc : c ≠ 0)
    (hL : alignLik M D (pt g₀) X ≠ 0) (h : Fin n) :
    bebSelectedProb M D pt (Pi.single g₀ c) X h = nebSelectedProb M D (pt g₀) (X h) := by
  simp [bebSelectedProb, bebWeight_single M D pt X hc hL]

/-- **With all prior weight on one point, BEB is NEB: mean of ω.** For a site model $M$, codon
model data $D$, a finite grid of parameter vectors $\theta_g$ and an alignment $X$, if the prior
weights are $c \ne 0$ at the grid point $g_0$ and $0$ elsewhere, and the likelihood of the
alignment at $\theta_{g_0}$ is nonzero, then at every site $h$ the average
$\sum_g w_g \sum_k \Pr_{\theta_g}(k \mid x_h)\,\omega_k(\theta_g)$, with
$w_g = \pi_g L_g / \sum_{g'} \pi_{g'} L_{g'}$ for the likelihoods $L_g$ of the alignment, is
$\sum_k \Pr_{\theta_{g_0}}(k \mid x_h)\,\omega_k(\theta_{g_0})$, with
$\Pr_\theta(k \mid x_h) = p_k f(x_h \mid \omega_k) / \sum_j p_j f(x_h \mid \omega_j)$ at the
proportions $p_k$ and ratios $\omega_k = \omega_k(\theta)$ of $\theta$ and $a/0$ read as $0$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites", for the posterior mean of $\omega$; derived here. -/
theorem bebMeanOmega_single [DecidableEq G] (M : SiteModel) (D : CodonModelData Lf ι α)
    (pt : G → Fin M.dim → ℝ) {n : ℕ} (X : Fin n → Lf → ι) {g₀ : G} {c : ℝ} (hc : c ≠ 0)
    (hL : alignLik M D (pt g₀) X ≠ 0) (h : Fin n) :
    bebMeanOmega M D pt (Pi.single g₀ c) X h =
      ∑ k, nebPosterior M D (pt g₀) (X h) k * M.omega (pt g₀) k := by
  simp [bebMeanOmega, bebWeight_single M D pt X hc hL]

end Grid

/-! ### Identification after the likelihood ratio test -/

/-- **Maximized log-likelihood of a site model over its joint fits.** For a site model $M$, codon
model data $D$, a choice whether the codon frequencies are estimated and an alignment $X$ of $n$
codon sites, $\ell = \sup \ell(D', \theta')$, the supremum of the log-likelihood of $M$ over the
admissible codon model data $D'$ with the tree topology, codon words and amino acids of $D$, and
the codon frequencies of $D$ unless they are estimated, and the parameters $\theta'$ in the
parameter set of $M$ under which every site has positive likelihood, with the supremum of an empty
set, or of a set unbounded above, read as $0$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites", which reports the log-likelihood value of each site model at
its maximum-likelihood estimates, and Protocol, "The Control File", "Substitution Model" ("the
variable estFreq specifies the use of observed codon frequencies from the data or estimation by
maximum likelihood"). -/
def jointMaxLogLik (M : SiteModel) (D : CodonModelData Lf ι α) (estimateFreq : Bool) {n : ℕ}
    (X : Fin n → Lf → ι) : ℝ :=
  sSup {ℓ | ∃ (D' : CodonModelData Lf ι α) (θ' : Fin M.dim → ℝ),
    IsJointFit M D estimateFreq X D' θ' ∧ M.logLik D' θ' X = ℓ}

/-- **Likelihood ratio test of two site models over their joint fits.** For site models $M_0$ and
$M_1$, codon model data $D$, a choice whether the codon frequencies are estimated, an alignment
$X$ of $n$ codon sites and a level $a$, the test rejects $M_0$ in favour of $M_1$ when
$2(\ell_1 - \ell_0) > c$. Here $\ell_i$ is the supremum of the log-likelihood of $M_i$ over the
admissible codon model data with the tree topology, codon words and amino acids of $D$, and the
codon frequencies of $D$ unless they are estimated, and the parameters in the parameter set of
$M_i$ under which every site has positive likelihood, each model fitted separately, with the
supremum of an empty set, or of a set unbounded above, read as $0$; and $c$ is the upper critical
value at level $a$ of the chi-square law whose degrees of freedom are the number of parameters of
the $\omega$ distribution of $M_1$ minus that of $M_0$, read as $0$ when $M_1$ has fewer, with the
critical value read as $0$ for $a \notin (0, 1)$. As the two fits share the branch lengths,
$\kappa$ and the codon frequencies, that difference is the difference of the models' numbers of
free parameters.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph (twice the
log-likelihood difference between the two compared models, $2\Delta\ell$, in a chi-square test
whose degree of freedom is the difference in the number of free parameters), and
Protocol, "The Control File", "Substitution Model" ("the variable estFreq specifies the use of
observed codon frequencies from the data or estimation by maximum likelihood"). -/
def JointLRTRejects (M₀ M₁ : SiteModel) (D : CodonModelData Lf ι α) (estimateFreq : Bool)
    {n : ℕ} (X : Fin n → Lf → ι) (a : ℝ) : Prop :=
  MathlibExt.Probability.Statistics.NestedMixtureLRT.ChiSquareLRTRejects (M₁.dim - M₀.dim) a
    (jointMaxLogLik M₀ D estimateFreq X) (jointMaxLogLik M₁ D estimateFreq X)

/-- **Site identified as positively selected.** For a null site model $M_0$, an alternative site
model $M_1$, codon model data $D$, a choice whether the codon frequencies are estimated, a finite
grid of parameter vectors $\theta_g$ of $M_1$ with prior weights $\pi_g$, an alignment $X$, a
level $a$ and a cutoff $c$, site $h$ is identified as positively selected when the likelihood
ratio test of $M_0$ against $M_1$ at level $a$ rejects $M_0$ and the Bayes empirical Bayes value
$\Pr(\omega > 1 \mid X)$ of site $h$ under $M_1$ exceeds $c$. The test rejects when
$2(\ell_1 - \ell_0)$ exceeds the upper critical value at level $a$ of the chi-square law whose
degrees of freedom are the number of parameters of the $\omega$ distribution of $M_1$ minus that of
$M_0$, which is the difference of the models' numbers of free parameters as the two fits share the
other parameters, with $\ell_0$ and $\ell_1$ the suprema of the log-likelihoods of the two models,
each over its own parameters, the branch lengths, $\kappa$ and, when they are estimated, the codon
frequencies, among the admissible fits with the tree topology, codon words and amino acids of $D$,
and the codon frequencies of $D$ unless they are estimated, under which every site has positive
likelihood. The supremum of an empty set, or of a set unbounded above, is read as $0$, a negative
difference of the numbers of parameters as $0$, and the critical value for $a \notin (0, 1)$ as
$0$. The value $\Pr(\omega > 1 \mid X)$ is
$\sum_g w_g \Pr_{\theta_g}(\omega > 1 \mid x_h)$, with
$w_g = \pi_g L_g / \sum_{g'} \pi_{g'} L_{g'}$ for the likelihoods $L_g$ of the alignment at the
grid points, $\Pr_{\theta_g}(\omega > 1 \mid x_h)$ the sum of
$p_k f(x_h \mid \omega_k) / \sum_j p_j f(x_h \mid \omega_j)$ over the classes $k$ with
$\omega_k > 1$ at the proportions $p_k$ and ratios $\omega_k$ of $\theta_g$, and $a/0$ read as
$0$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect
Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution" ("If the LRT favors M2a or M8, we
may ask: which sites in the gene are under positive selection?"), and Protocol, "Site Models With
Heterogeneous ω Across Sites" and "Branch-site Model With Heterogeneous ω Across Branches and
Sites", which list the sites whose posterior probability exceeds 50%, 95% or 99%, and
Protocol, "The Control File", "Substitution Model" ("the variable estFreq specifies the use of
observed codon frequencies from the data or estimation by maximum likelihood"); the
cutoff as a parameter is introduced here. -/
def IsIdentifiedSite (M₀ M₁ : SiteModel) (D : CodonModelData Lf ι α) (estimateFreq : Bool)
    {G : Type*} [Fintype G] (pt : G → Fin M₁.dim → ℝ) (prior : G → ℝ) {n : ℕ}
    (X : Fin n → Lf → ι) (a c : ℝ) (h : Fin n) : Prop :=
  JointLRTRejects M₀ M₁ D estimateFreq X a ∧ c < bebSelectedProb M₁ D pt prior X h

end Domains.Biology.Phylogenetics.EmpiricalBayesSites
