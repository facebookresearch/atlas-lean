/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.AgreementCoupledCategorical
public import MathlibExt.Probability.Distributions.Dirichlet
public import CSLibExt.MachineLearning.Sampling.MonteCarlo
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Multiple Dataset Integration: the dependent allocation prior

Genes `i : Fin n` are measured in `K` datasets. Dataset `k` is a finite Dirichlet-multinomial
allocation (DMA) mixture with `N` components: component `c` has parameter `θ_{ck}` drawn from a
prior `G⁽⁰⁾_k`, the mixture proportions `π_{·k}` follow the symmetric Dirichlet law
`Dirichlet(α_k/N, …, α_k/N)`, and the measurement `x_{ik}` of gene `i` has density
`f_k(· | θ_{c_{ik} k})` with respect to a reference measure `ν_k`, where `c_{ik}` is the component
allocation of gene `i` in dataset `k`. The densities may differ between datasets. Multiple
Dataset Integration (MDI) couples the allocations of each gene through the conditional prior
`p(c_{i1}, …, c_{iK} | π, Φ) ∝ ∏ₖ π_{c_{ik} k} ∏_{k < l} (1 + φ_{kl} 𝟙[c_{ik} = c_{il}])`,
independently over genes, with nonnegative association parameters `φ_{kl}` drawn from a prior.
Component `c` of dataset `k` is identified with component `c` of dataset `l`. The generic law
(`ProbabilityTheory.agreementLaw` and its two-dataset formulas) lives in
`MathlibExt.Probability.Distributions.AgreementCoupledCategorical`.

## Main definitions

* `symmetricDirichlet N a`: the law `Dirichlet(a/N, …, a/N)` of mixture proportions.
* `Model`: the data of an MDI model (reference measures and component densities, component
  priors, mass parameters and the prior of the association parameters).
* `Model.componentLaw`: the component distribution `F(θ) = f_k(· | θ) ν_k`.
* `DatasetParams`, `Params`, `Model.datasetPrior`, `Model.paramPrior`: the parameters of one
  dataset and of the whole model, and their priors.
* `allocationPrior π φ`: the MDI conditional prior of the allocations of one gene.
* `Model.dmaDensity`, `Model.jointDensity`, `Model.jointLaw`: the joint density of allocations
  and measurements in one DMA mixture, the joint density of the MDI model and its joint law of
  parameters, allocations and measurements.
* `Model.allocationMass`: the parameter-marginal joint density `m(c, x)` of allocations and
  measurements.
* `posteriorProb m A`, `fusionEvent`, `fusionProb m S i`, `fusionFraction`, `fusedGenes m S`:
  for unnormalized posterior masses `m` of the allocations (for the MDI model,
  `m c = M.allocationMass n c x`), the posterior probability of a set of allocations, the event
  that the allocations of gene `i` agree on a set `S` of datasets, its posterior probability
  (the posterior fusion probability), its frequency among sampled allocations, and the genes
  whose posterior fusion probability exceeds `1/2`.
* `posteriorMeasure m`: the posterior law of the allocations.

## Main results

* `isProbabilityMeasure_symmetricDirichlet`, `Model.isProbabilityMeasure_componentLaw` and
  `Model.isProbabilityMeasure_paramPrior`: for a positive mass parameter the symmetric Dirichlet
  law is a probability measure, and so are the component laws and the parameter prior.
  `ae_symmetricDirichlet`: for `0 < N`, the proportions are almost surely positive and sum to
  `1`.
* `allocationPrior_zero` and `iIndepFun_allocationPrior_zero`: if all `φ_{kl}` vanish and every
  `π_{·k}` has nonnegative entries summing to `1`, the allocations of a gene are independent
  categorical draws from the `π_{·k}`.
* `Model.jointDensity_of_coupling_zero`: under the same hypotheses on `π` and `Φ`, the joint
  density of the MDI model is the product over datasets of the DMA joint densities, so given
  such parameters the `K` datasets are independent DMA mixtures.
* `Model.jointLaw_allocation_data`: for every allocation `c` and every measurable set `B` of
  measurements, the joint law gives `{allocations = c, measurements ∈ B}` the mass
  `∫_B m(c, x) dν(x)`, so `m` is the joint density of allocations and measurements.
* `posteriorProb_le_one` and `posteriorProb_univ`: posterior probabilities are at most `1`, and
  the whole allocation space has posterior probability `1` when the total mass is positive and
  finite.
* `fusionProb_singleton` and `fusionProb_anti`: when the total mass is positive and finite every
  gene is fused across a single dataset with probability `1`, and for `S ⊆ T` the posterior
  fusion probability across `T` is at most the one across `S`.
* `fusionFraction_mem_Icc`: sample fusion fractions lie in `[0, 1]`.
* `posteriorMeasure_apply`, `fusionFraction_eq_mcEstimate` and `tendsto_fusionFraction`: the
  posterior law `posteriorMeasure m` gives every finite set of allocations its posterior
  probability, the sample fusion fraction is the Monte Carlo estimate `mcEstimate` of CSLibExt,
  and for measurable pairwise independent samples whose laws are all the posterior law, the
  sample fusion fraction tends almost surely to the posterior fusion probability.

## References

* P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, *Bayesian correlated
  clustering to integrate multiple datasets*, Bioinformatics 28 (2012) 3290–3297,
  <https://doi.org/10.1093/bioinformatics/bts595> (PMC3519452), Sections 2.1–2.4,
  Eqs. (1)–(3).
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.Omics.MultipleDatasetIntegration

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-! ### Priors of one dataset -/

/-- **Symmetric Dirichlet prior on mixture proportions.** For $N \ge 1$ components and a mass
parameter $a$, the Dirichlet distribution $\mathrm{Dirichlet}(a/N, \dots, a/N)$ on
$\mathbb{R}^N$, that is `dirichletMeasure` with every parameter equal to $a/N$. For $N = 0$ it is
the Dirac measure at the unique point of $\mathbb{R}^0$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eq. (2). -/
noncomputable def symmetricDirichlet : (N : ℕ) → ℝ → Measure (Fin N → ℝ)
  | 0, _ => Measure.dirac 0
  | m + 1, a => dirichletMeasure fun _ : Fin (m + 1) => a / ((m + 1 : ℕ) : ℝ)

/-- **The symmetric Dirichlet prior is a probability measure.** For every number $N$ of
components and every positive mass parameter $a$, the law $\mathrm{Dirichlet}(a/N, \dots, a/N)$
is a probability measure.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eq. (2). -/
theorem isProbabilityMeasure_symmetricDirichlet (N : ℕ) {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (symmetricDirichlet N a) := by
  cases N with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ m => exact isProbabilityMeasure_dirichletMeasure fun _ => div_pos ha (by positivity)

/-- **Symmetric Dirichlet proportions form a probability vector.** For $N \ge 1$ components and
every mass parameter $a$, almost every $\pi$ under $\mathrm{Dirichlet}(a/N, \dots, a/N)$ has
positive entries summing to $1$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eq. (2). -/
theorem ae_symmetricDirichlet {N : ℕ} (hN : 0 < N) (a : ℝ) :
    ∀ᵐ π ∂symmetricDirichlet N a, (∀ c, 0 < π c) ∧ ∑ c, π c = 1 := by
  cases N with
  | zero => omega
  | succ m => exact ae_dirichletMeasure _

/-! ### The model -/

/-- **Multiple Dataset Integration model.** The data of an MDI model with `K` datasets and `N`
mixture components per dataset, where dataset `k` has parameter space `Θ k` and measurement
space `X k`:

* a σ-finite reference measure $\nu_k$ on `X k` and a component density $f_k(x \mid \theta)$
  with respect to $\nu_k$, jointly measurable in $(\theta, x)$ and integrating to $1$ in $x$ for
  every $\theta$;
* the prior $G^{(0)}_k$ of the component parameters, a probability measure on `Θ k`;
* the mass parameter $\alpha_k > 0$ of the symmetric Dirichlet prior of the mixture proportions;
* the prior of the association parameters $\Phi = (\varphi_{kl})$, a probability measure on
  $\mathbb{R}^{K \times K}$ under which almost every $\Phi$ has nonnegative entries. Only the
  entries $\varphi_{kl}$ with $k < l$ enter the model.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Sections 2.1–2.3,
Eqs. (1)–(3). -/
structure Model (K N : ℕ) (Θ X : Fin K → Type*) [∀ k, MeasurableSpace (Θ k)]
    [∀ k, MeasurableSpace (X k)] where
  /-- The reference measure `ν_k` on the measurements of dataset `k`. -/
  ref : ∀ k, Measure (X k)
  /-- Each reference measure is σ-finite. -/
  sigmaFinite_ref : ∀ k, SigmaFinite (ref k)
  /-- The component density `f_k(x | θ)` of dataset `k` with respect to `ν_k`. -/
  density : ∀ k, Θ k → X k → ℝ≥0∞
  /-- Each component density is jointly measurable in `(θ, x)`. -/
  measurable_density : ∀ k, Measurable (Function.uncurry (density k))
  /-- Each component density integrates to `1` against `ν_k`. -/
  lintegral_density : ∀ k θ, ∫⁻ x, density k θ x ∂ref k = 1
  /-- The prior `G⁽⁰⁾_k` of the component parameters of dataset `k`. -/
  basePrior : ∀ k, ProbabilityMeasure (Θ k)
  /-- The mass parameter `α_k` of dataset `k`. -/
  mass : Fin K → ℝ
  /-- Each mass parameter is positive. -/
  mass_pos : ∀ k, 0 < mass k
  /-- The prior of the association parameters `Φ = (φ_kl)`. -/
  couplingPrior : ProbabilityMeasure (Fin K → Fin K → ℝ)
  /-- Almost every association matrix has nonnegative entries. -/
  coupling_nonneg : ∀ᵐ φ ∂(couplingPrior : Measure (Fin K → Fin K → ℝ)), ∀ k l, 0 ≤ φ k l

variable {K N : ℕ} {Θ X : Fin K → Type*} [∀ k, MeasurableSpace (Θ k)]
  [∀ k, MeasurableSpace (X k)]

/-- **Component distribution of a dataset.** For dataset $k$ and a component parameter
$\theta$, the measure $F(\theta)$ on the measurements of dataset $k$ with density
$f_k(\cdot \mid \theta)$ with respect to $\nu_k$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eqs. (1)–(2). -/
noncomputable def Model.componentLaw (M : Model K N Θ X) (k : Fin K) (θ : Θ k) :
    Measure (X k) :=
  (M.ref k).withDensity (M.density k θ)

/-- **Component distributions are probability measures.** For every dataset $k$ and component
parameter $\theta$, the component distribution $F(\theta)$ is a probability measure.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eqs. (1)–(2). -/
theorem Model.isProbabilityMeasure_componentLaw (M : Model K N Θ X) (k : Fin K) (θ : Θ k) :
    IsProbabilityMeasure (M.componentLaw k θ) :=
  ⟨by rw [Model.componentLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    M.lintegral_density]⟩

/-- **Parameters of one dataset.** The pair $(\pi_{\cdot k}, \theta_{\cdot k})$ of mixture
proportions $\pi_{\cdot k} \in \mathbb{R}^N$ and component parameters
$\theta_{\cdot k} : \{1, \dots, N\} \to T$ of one dataset.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eq. (2). -/
abbrev DatasetParams (N : ℕ) (T : Type*) := (Fin N → ℝ) × (Fin N → T)

/-- **Parameters of the MDI model.** The parameters of every dataset together with the matrix
$\Phi = (\varphi_{kl})$ of association parameters.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
abbrev Params (K N : ℕ) (Θ : Fin K → Type*) :=
  (∀ k, DatasetParams N (Θ k)) × (Fin K → Fin K → ℝ)

/-- **Prior of the parameters of one dataset.** For dataset $k$, the product of the symmetric
Dirichlet law $\mathrm{Dirichlet}(\alpha_k/N, \dots, \alpha_k/N)$ of the mixture proportions and
of $N$ independent copies of the component prior $G^{(0)}_k$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eq. (2). -/
noncomputable def Model.datasetPrior (M : Model K N Θ X) (k : Fin K) :
    Measure (DatasetParams N (Θ k)) :=
  (symmetricDirichlet N (M.mass k)).prod
    (Measure.pi fun _ : Fin N => (M.basePrior k : Measure (Θ k)))

/-- **Prior of the parameters of the MDI model.** The product of the dataset priors over the
$K$ datasets and of the prior of the association parameters.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Sections 2.1–2.2,
Eqs. (2)–(3). -/
noncomputable def Model.paramPrior (M : Model K N Θ X) : Measure (Params K N Θ) :=
  (Measure.pi M.datasetPrior).prod (M.couplingPrior : Measure (Fin K → Fin K → ℝ))

/-- **The parameter prior is a probability measure.** For every MDI model, the prior of the
parameters of the whole model is a probability measure.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Sections 2.1–2.2,
Eqs. (2)–(3). -/
theorem Model.isProbabilityMeasure_paramPrior (M : Model K N Θ X) :
    IsProbabilityMeasure M.paramPrior := by
  have : ∀ k, IsProbabilityMeasure (symmetricDirichlet N (M.mass k)) := fun k =>
    isProbabilityMeasure_symmetricDirichlet N (M.mass_pos k)
  have : ∀ k, IsProbabilityMeasure (M.datasetPrior k) := fun k => by
    rw [Model.datasetPrior]; infer_instance
  rw [Model.paramPrior]
  infer_instance

/-! ### The dependent allocation prior -/

/-- **MDI conditional prior of the allocations of one gene.** Given mixture proportions
$\pi_{ck}$ and association parameters $\varphi_{kl}$, the agreement-coupled law
`agreementLaw π φ` on allocation vectors $(c_1, \dots, c_K) \in \{1, \dots, N\}^K$: the measure
giving each allocation vector the weight
$\prod_k \pi_{c_k k} \prod_{k < l} (1 + \varphi_{kl} \mathbf{1}[c_k = c_l])$ divided by the
sum of these weights over all allocation vectors.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
noncomputable def allocationPrior (π : Fin K → Fin N → ℝ) (φ : Fin K → Fin K → ℝ) :
    Measure (Fin K → Fin N) :=
  agreementLaw π φ

/-- **Zero association gives independent DMA allocations.** If every $\pi_{\cdot k}$ has
nonnegative entries summing to $1$ and all association parameters vanish, the MDI conditional
prior of the allocations of a gene is the product of the categorical laws
$\mathrm{Cat}(\pi_{\cdot k})$ of the $K$ datasets.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
the paragraph after Eq. (3). -/
theorem allocationPrior_zero {π : Fin K → Fin N → ℝ} (hπ0 : ∀ k c, 0 ≤ π k c)
    (hπ : ∀ k, ∑ c, π k c = 1) :
    allocationPrior π 0 = Measure.pi fun k => MathlibExt.Probability.weightLaw (π k) :=
  agreementLaw_zero hπ0 hπ

/-- **Zero association makes the allocations independent across datasets.** If every
$\pi_{\cdot k}$ has nonnegative entries summing to $1$ and all association parameters vanish,
the allocations $c_1, \dots, c_K$ of a gene are mutually independent under the MDI conditional
prior.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
the paragraph after Eq. (3). -/
theorem iIndepFun_allocationPrior_zero {π : Fin K → Fin N → ℝ} (hπ0 : ∀ k c, 0 ≤ π k c)
    (hπ : ∀ k, ∑ c, π k c = 1) :
    iIndepFun (fun k (c : Fin K → Fin N) => c k) (allocationPrior π 0) :=
  iIndepFun_agreementLaw_zero hπ0 hπ

/-! ### Joint densities and the joint law -/

/-- **Joint density of one DMA mixture.** For dataset $k$ with parameters
$(\pi_{\cdot k}, \theta_{\cdot k})$, allocations $c_{1k}, \dots, c_{nk}$ and measurements
$x_{1k}, \dots, x_{nk}$, the density
$\prod_i \pi_{c_{ik} k} \cdot \prod_i f_k(x_{ik} \mid \theta_{c_{ik} k})$, where the product of
the proportions is read in $[0, \infty]$ through $\max(\cdot, 0)$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eq. (2). -/
noncomputable def Model.dmaDensity (M : Model K N Θ X) {n : ℕ} (k : Fin K)
    (p : DatasetParams N (Θ k)) (c : Fin n → Fin N) (x : Fin n → X k) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, p.1 (c i)) * ∏ i, M.density k (p.2 (c i)) (x i)

/-- **Joint density of the MDI model.** For parameters $\psi = ((\pi_{\cdot k},
\theta_{\cdot k})_k, \Phi)$, allocations $c_{ik}$ and measurements $x_{ik}$ of $n$ genes, the
density $\prod_i q(c_{i\cdot}) \cdot \prod_i \prod_k f_k(x_{ik} \mid \theta_{c_{ik} k})$, where
$q(c_{i\cdot})$ is the MDI conditional prior probability of the allocations of gene $i$ given
$\pi$ and $\Phi$, and the product of these probabilities is read in $[0, \infty]$ through
$\max(\cdot, 0)$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Sections 2.1–2.2,
Eqs. (2)–(3). -/
noncomputable def Model.jointDensity (M : Model K N Θ X) (n : ℕ) (ψ : Params K N Θ)
    (c : Fin n → Fin K → Fin N) (x : Fin n → ∀ k, X k) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, agreementProb (fun k => (ψ.1 k).1) ψ.2 (c i)) *
    ∏ i, ∏ k, M.density k ((ψ.1 k).2 (c i k)) (x i k)

/-- **Joint law of the MDI model.** The measure on parameters, allocations and measurements of
$n$ genes with density `M.jointDensity n` with respect to the product of the parameter prior,
the counting measure on allocations and the product of the reference measures $\nu_k$ over
genes and datasets.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Sections 2.1–2.2,
Eqs. (2)–(3). -/
noncomputable def Model.jointLaw (M : Model K N Θ X) (n : ℕ) :
    Measure (Params K N Θ × (Fin n → Fin K → Fin N) × (Fin n → ∀ k, X k)) :=
  (M.paramPrior.prod
    (Measure.count.prod (Measure.pi fun _ : Fin n => Measure.pi M.ref))).withDensity
      fun p => M.jointDensity n p.1 p.2.1 p.2.2

private theorem measurable_jointDensity_slice (M : Model K N Θ X) (n : ℕ)
    (c : Fin n → Fin K → Fin N) :
    Measurable fun q : Params K N Θ × (Fin n → ∀ k, X k) => M.jointDensity n q.1 c q.2 := by
  unfold Model.jointDensity
  refine Measurable.mul ?_ ?_
  · refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => ?_)
    exact (measurable_agreementProb (c i)).comp
      (Measurable.prodMk (by fun_prop) (by fun_prop))
  · refine Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun k _ => ?_
    exact (M.measurable_density k).comp (Measurable.prodMk (by fun_prop) (by fun_prop))

private theorem measurable_jointDensity (M : Model K N Θ X) (n : ℕ) :
    Measurable fun p : Params K N Θ × (Fin n → Fin K → Fin N) × (Fin n → ∀ k, X k) =>
      M.jointDensity n p.1 p.2.1 p.2.2 := by
  have h : Measurable fun r : (Params K N Θ × (Fin n → ∀ k, X k)) × (Fin n → Fin K → Fin N) =>
      M.jointDensity n r.1.1 r.2 r.1.2 :=
    measurable_from_prod_countable_left fun c => measurable_jointDensity_slice M n c
  exact h.comp (f := fun p : Params K N Θ × (Fin n → Fin K → Fin N) × (Fin n → ∀ k, X k) =>
    ((p.1, p.2.2), p.2.1)) (by fun_prop)

/-- **Zero association gives K independent DMA mixtures.** If all association parameters
vanish and every $\pi_{\cdot k}$ has nonnegative entries summing to $1$, then for all
allocations and measurements the joint density of the MDI model is the product over the $K$
datasets of the joint densities of the DMA mixtures of the datasets.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
the paragraph after Eq. (3). -/
theorem Model.jointDensity_of_coupling_zero (M : Model K N Θ X) {n : ℕ} {ψ : Params K N Θ}
    (hφ : ψ.2 = 0) (hπ0 : ∀ k c, 0 ≤ (ψ.1 k).1 c) (hπ : ∀ k, ∑ c, (ψ.1 k).1 c = 1)
    (c : Fin n → Fin K → Fin N) (x : Fin n → ∀ k, X k) :
    M.jointDensity n ψ c x = ∏ k, M.dmaDensity k (ψ.1 k) (fun i => c i k) (fun i => x i k) := by
  rw [Model.jointDensity, hφ]
  simp only [agreementProb_zero hπ, Model.dmaDensity]
  rw [prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg fun k _ =>
    prod_nonneg fun i _ => hπ0 k (c i k)]
  congr 1
  · rw [prod_comm]
  · exact prod_comm

/-! ### Posterior probabilities and fusion -/

/-- **Parameter-marginal joint density of allocations and data.** For allocations $c$ and
measurements $x$ of $n$ genes, the integral $m(c, x)$ of the joint density of the MDI model at
$(\psi, c, x)$ against the parameter prior in $\psi$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Sections 2.2 and
2.4. -/
noncomputable def Model.allocationMass (M : Model K N Θ X) (n : ℕ) (c : Fin n → Fin K → Fin N)
    (x : Fin n → ∀ k, X k) : ℝ≥0∞ :=
  ∫⁻ ψ, M.jointDensity n ψ c x ∂M.paramPrior

/-- **The parameter-marginal density is the joint density of allocations and data.** For
every allocation $c$ of $n$ genes and every measurable set $B$ of measurements, the joint law of
the MDI model gives the event $\{\text{allocations} = c, \text{measurements} \in B\}$ the mass
$\int_B m(c, x) \, d\nu^{\otimes}(x)$, where $m$ is the parameter-marginal joint density and
$\nu^{\otimes}$ is the product of the reference measures over genes and datasets.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Sections 2.2 and
2.4. -/
theorem Model.jointLaw_allocation_data (M : Model K N Θ X) (n : ℕ) (c : Fin n → Fin K → Fin N)
    {B : Set (Fin n → ∀ k, X k)} (hB : MeasurableSet B) :
    M.jointLaw n (Set.univ ×ˢ ({c} ×ˢ B)) =
      ∫⁻ x in B, M.allocationMass n c x ∂Measure.pi fun _ : Fin n => Measure.pi M.ref := by
  have := M.sigmaFinite_ref
  have := M.isProbabilityMeasure_paramPrior
  rw [Model.jointLaw, withDensity_apply _
      (MeasurableSet.univ.prod ((measurableSet_singleton c).prod hB)),
    ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_singleton, Measure.count_singleton, one_smul, Measure.dirac_prod,
    lintegral_prod _ (measurable_jointDensity M n).aemeasurable]
  have h1 : ∀ ψ : Params K N Θ, ∫⁻ y, M.jointDensity n ψ y.1 y.2
      ∂Measure.map (Prod.mk c) ((Measure.pi fun _ : Fin n => Measure.pi M.ref).restrict B) =
        ∫⁻ x in B, M.jointDensity n ψ c x ∂Measure.pi fun _ : Fin n => Measure.pi M.ref := by
    intro ψ
    have hf : Measurable fun y : (Fin n → Fin K → Fin N) × (Fin n → ∀ k, X k) =>
        M.jointDensity n ψ y.1 y.2 :=
      (measurable_jointDensity M n).comp (f := Prod.mk ψ) measurable_prodMk_left
    rw [lintegral_map hf measurable_prodMk_left]
  simp only [h1]
  rw [lintegral_lintegral_swap (f := fun ψ x => M.jointDensity n ψ c x)
    (measurable_jointDensity_slice M n c).aemeasurable]
  simp only [Model.allocationMass]

/-- **Posterior probability of a set of allocations.** For unnormalized posterior masses
$m(c) \in [0, \infty]$ of the allocations $c$ of $n$ genes and a finite set $A$ of allocations,
the quotient $\sum_{c \in A} m(c) / \sum_c m(c)$ (Bayes' formula), computed in $[0, \infty]$, so
that it is $0$ when the total mass is $0$ or $\infty$. For the MDI model the masses are the
parameter-marginal joint densities $m(c) = $ `M.allocationMass n c x` of the measurements $x$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
noncomputable def posteriorProb {n : ℕ} (m : (Fin n → Fin K → Fin N) → ℝ≥0∞)
    (A : Finset (Fin n → Fin K → Fin N)) : ℝ≥0∞ :=
  (∑ c ∈ A, m c) / ∑ c, m c

/-- **Fusion event.** For a set $S$ of datasets and a gene $i$, the set of allocations $c$ of
$n$ genes with $c_{ik} = c_{il}$ for all $k, l \in S$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
def fusionEvent (n : ℕ) (S : Finset (Fin K)) (i : Fin n) : Finset (Fin n → Fin K → Fin N) :=
  univ.filter fun c => ∀ k ∈ S, ∀ l ∈ S, c i k = c i l

/-- **Posterior fusion probability.** For unnormalized posterior masses $m$ of the allocations
of $n$ genes, a set $S$ of datasets and a gene $i$, the posterior probability
$\Pr(c_{ik} \text{ equal for all } k \in S)$ of the fusion event. For the masses
$m(c) = $ `M.allocationMass n c x` of the MDI model it is the posterior fusion probability of
gene $i$ across $S$ given the measurements $x$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
noncomputable def fusionProb {n : ℕ} (m : (Fin n → Fin K → Fin N) → ℝ≥0∞) (S : Finset (Fin K))
    (i : Fin n) : ℝ≥0∞ :=
  posteriorProb m (fusionEvent n S i)

/-- **Sample estimate of a fusion probability.** For $T$ sampled allocations
$c^{(1)}, \dots, c^{(T)}$ of $n$ genes, a set $S$ of datasets and a gene $i$, the fraction
$\#\{t : c^{(t)}_{ik} = c^{(t)}_{il} \text{ for all } k, l \in S\} / T$ of samples in the fusion
event, with the Lean convention $0 / 0 = 0$ for $T = 0$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
noncomputable def fusionFraction {n T : ℕ} (samples : Fin T → Fin n → Fin K → Fin N)
    (S : Finset (Fin K)) (i : Fin n) : ℝ :=
  ((univ.filter fun t => samples t ∈ fusionEvent n S i).card : ℝ) / T

/-- **Fused genes.** For unnormalized posterior masses $m$ of the allocations of $n$ genes and a
set $S$ of datasets, the set of genes $i$ whose posterior fusion probability across $S$ exceeds
$1/2$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
noncomputable def fusedGenes {n : ℕ} (m : (Fin n → Fin K → Fin N) → ℝ≥0∞) (S : Finset (Fin K)) :
    Finset (Fin n) :=
  univ.filter fun i => 2⁻¹ < fusionProb m S i

/-- **Posterior probabilities are at most one.** For all unnormalized posterior masses $m$ of
the allocations of $n$ genes and every finite set $A$ of allocations, the posterior probability
of $A$ is at most $1$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem posteriorProb_le_one {n : ℕ} (m : (Fin n → Fin K → Fin N) → ℝ≥0∞)
    (A : Finset (Fin n → Fin K → Fin N)) : posteriorProb m A ≤ 1 := by
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact sum_le_sum_of_subset (subset_univ A)

/-- **The allocation space has posterior probability one.** For unnormalized posterior masses
$m$ of the allocations of $n$ genes whose total $\sum_c m(c)$ is positive and finite, the set of
all allocations has posterior probability $1$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem posteriorProb_univ {n : ℕ} {m : (Fin n → Fin K → Fin N) → ℝ≥0∞} (h0 : ∑ c, m c ≠ 0)
    (htop : ∑ c, m c ≠ ∞) : posteriorProb m univ = 1 :=
  ENNReal.div_self h0 htop

/-- **Every gene is fused across one dataset.** For unnormalized posterior masses $m$ of the
allocations of $n$ genes whose total $\sum_c m(c)$ is positive and finite, every gene has
posterior fusion probability $1$ across a single dataset.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem fusionProb_singleton {n : ℕ} {m : (Fin n → Fin K → Fin N) → ℝ≥0∞} (h0 : ∑ c, m c ≠ 0)
    (htop : ∑ c, m c ≠ ∞) (k : Fin K) (i : Fin n) : fusionProb m {k} i = 1 := by
  have : fusionEvent (N := N) n {k} i = univ := by
    ext c; simp [fusionEvent]
  rw [fusionProb, this, posteriorProb_univ h0 htop]

/-- **Fusion across more datasets is less probable.** For all unnormalized posterior masses $m$
of the allocations of $n$ genes, sets $S \subseteq T$ of datasets and every gene $i$, the
posterior fusion probability across $T$ is at most the posterior fusion probability across $S$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem fusionProb_anti {n : ℕ} (m : (Fin n → Fin K → Fin N) → ℝ≥0∞) {S T : Finset (Fin K)}
    (hST : S ⊆ T) (i : Fin n) : fusionProb m T i ≤ fusionProb m S i := by
  refine ENNReal.div_le_div_right (sum_le_sum_of_subset fun c hc => ?_) _
  simp only [fusionEvent, mem_filter, mem_univ, true_and] at hc ⊢
  exact fun k hk l hl => hc k (hST hk) l (hST hl)

/-- **Sample fusion fractions lie in the unit interval.** For every family of $T$ sampled
allocations, every set $S$ of datasets and every gene $i$, the sample fusion fraction lies in
$[0, 1]$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem fusionFraction_mem_Icc {n T : ℕ} (samples : Fin T → Fin n → Fin K → Fin N)
    (S : Finset (Fin K)) (i : Fin n) : fusionFraction samples S i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by unfold fusionFraction; positivity, ?_⟩
  unfold fusionFraction
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · rw [div_le_one (by exact_mod_cast hT)]
    have := card_filter_le (univ : Finset (Fin T)) fun t => samples t ∈ fusionEvent n S i
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this

/-- **Posterior law of the allocations.** For unnormalized posterior masses $m$ of the
allocations of $n$ genes, the measure $\sum_c p(c) \, \delta_c$ on allocations, where
$p(c) = m(c) / \sum_{c'} m(c')$ is the posterior probability of $\{c\}$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
noncomputable def posteriorMeasure {n : ℕ} (m : (Fin n → Fin K → Fin N) → ℝ≥0∞) :
    Measure (Fin n → Fin K → Fin N) :=
  ∑ c, posteriorProb m {c} • Measure.dirac c

/-- **The posterior law gives each set its posterior probability.** For all unnormalized
posterior masses $m$ of the allocations of $n$ genes and every finite set $A$ of allocations,
the posterior law gives $A$ the mass $\sum_{c \in A} m(c) / \sum_c m(c)$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem posteriorMeasure_apply {n : ℕ} (m : (Fin n → Fin K → Fin N) → ℝ≥0∞)
    (A : Finset (Fin n → Fin K → Fin N)) : posteriorMeasure m A = posteriorProb m A := by
  classical
  simp only [posteriorMeasure, posteriorProb, sum_singleton, div_eq_mul_inv, sum_mul]
  simp [Measure.dirac_apply, Set.indicator_apply, sum_ite_mem]

/-- **The sample fusion fraction is a Monte Carlo estimate.** For samples
$X_0, X_1, \ldots : \Omega \to$ (allocations of $n$ genes), every $T$ and every $\omega$, the
fraction of $X_0(\omega), \dots, X_{T-1}(\omega)$ in the fusion event of gene $i$ across $S$ is the
Monte Carlo estimate `mcEstimate` of the indicator of the fusion event from the first $T$
samples.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem fusionFraction_eq_mcEstimate {n T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → Fin n → Fin K → Fin N) (ω : Ω) (S : Finset (Fin K)) (i : Fin n) :
    fusionFraction (fun t : Fin T => X t ω) S i =
      Cslib.MachineLearning.Sampling.mcEstimate
        (fun c => if c ∈ fusionEvent n S i then (1 : ℝ) else 0) X T ω := by
  rw [fusionFraction, Cslib.MachineLearning.Sampling.mcEstimate, card_filter, Nat.cast_sum,
    div_eq_inv_mul, sum_range fun t => if X t ω ∈ fusionEvent n S i then (1 : ℝ) else 0]
  simp

/-- **Sample fusion fractions converge to the posterior fusion probability.** Let $m$ be
unnormalized posterior masses of the allocations of $n$ genes and let
$X_0, X_1, \ldots : \Omega \to$ (allocations) be measurable, pairwise independent under $\mu$,
each with law the posterior law of $m$. Then for every set $S$ of datasets and every gene $i$,
for $\mu$-almost every $\omega$ the fraction of $X_0(\omega), \dots, X_{T-1}(\omega)$ in the fusion
event tends to the posterior fusion probability of $i$ across $S$ (as a real number) when
$T \to \infty$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem tendsto_fusionFraction {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (m : (Fin n → Fin K → Fin N) → ℝ≥0∞) {X : ℕ → Ω → Fin n → Fin K → Fin N}
    (hX : ∀ t, Measurable (X t)) (hlaw : ∀ t, μ.map (X t) = posteriorMeasure m)
    (hindep : Pairwise fun s t => IndepFun (X s) (X t) μ) (S : Finset (Fin K)) (i : Fin n) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun T => fusionFraction (fun t : Fin T => X t ω) S i)
      Filter.atTop (nhds (fusionProb m S i).toReal) := by
  have hfin : IsFiniteMeasure (posteriorMeasure m) := by
    refine ⟨?_⟩
    rw [← coe_univ, posteriorMeasure_apply]
    exact (posteriorProb_le_one m univ).trans_lt ENNReal.one_lt_top
  have hind : (fun c => if c ∈ fusionEvent n S i then (1 : ℝ) else 0) =
      (↑(fusionEvent (N := N) n S i) : Set (Fin n → Fin K → Fin N)).indicator 1 := by
    funext c
    simp [Set.indicator_apply]
  have hint : ∫ c, (if c ∈ fusionEvent n S i then (1 : ℝ) else 0) ∂posteriorMeasure m =
      (fusionProb m S i).toReal := by
    rw [hind, integral_indicator_one (fusionEvent n S i).measurableSet, measureReal_def,
      posteriorMeasure_apply, fusionProb]
  filter_upwards [Cslib.MachineLearning.Sampling.tendsto_mcEstimate (measurable_of_countable _)
    (Integrable.of_finite) hX hlaw hindep] with ω hω
  rw [← hint]
  refine hω.congr fun T => ?_
  rw [fusionFraction_eq_mcEstimate]

end Domains.Biology.Omics.MultipleDatasetIntegration
