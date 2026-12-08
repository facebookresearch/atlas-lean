/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.HierarchicalCountPooled
public import Domains.Biology.Omics.NBGammaOverdispersion
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public noncomputable section

namespace WantedExt.Biology.ConjugatePoissonGammaWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Omics.HierarchicalCountPooled
open scoped BigOperators Nat

/-- Write $Y=\sum_j y_j$ and $s_j=c_jv_j$. This function returns
$\frac{b^\alpha\Gamma(Y+\alpha)}{\Gamma(\alpha)\prod_j y_j!}\,(\prod_j s_j^{y_j})(b+\sum_j s_j)^{-(Y+\alpha)}$.
For positive shape, rate and exposures, this is the subject likelihood conditional on the cell
effects. -/
def subjectLikelihoodClosedForm {n : ℕ} (α b : ℝ) (c v : Fin n → ℝ)
    (y : Fin n → ℕ) : ℝ :=
  b ^ α * Real.Gamma ((∑ j, y j : ℕ) + α) /
      (Real.Gamma α * ∏ j, (y j)! : ℝ) *
    (∏ j, (c j * v j) ^ y j) *
    (b + ∑ j, c j * v j) ^ (-((∑ j, y j : ℕ) + α))

/-- **Conjugate Poisson–gamma subject likelihood.** In the [negative binomial gamma mixed
model](overdispersion-decomposition-in-the-negative-binomial-gamma-mixed-model.md), write the
negative binomial as a Poisson–gamma mixture:
$y_{ij} \mid \omega_i, \upsilon_{ij} \sim \mathrm{Poisson}(\omega_i \upsilon_{ij} c_{ij})$ with
$c_{ij} = \pi_{ij} e^{x_{ij}^T\beta}$ for library sizes $\pi_{ij} > 0$, cell-level
$\upsilon_{ij} \sim \mathrm{Gamma}(\phi, \phi)$ and subject-level
$\omega_i \sim \mathrm{Gamma}(\alpha, \lambda)$, all independent, where $\phi, \alpha, \lambda > 0$.

**Proposition.** Conditionally on positive cell-level effects
$\upsilon_i = (\upsilon_{i1}, \dots, \upsilon_{in_i})$, the likelihood of subject $i$'s counts after
integrating out $\omega_i$ is

$$\int_0^\infty \prod_{j=1}^{n_i} \frac{e^{-\omega c_{ij}\upsilon_{ij}} (\omega
c_{ij}\upsilon_{ij})^{y_{ij}}}{y_{ij}!}\, \frac{\lambda^\alpha \omega^{\alpha - 1}
e^{-\lambda\omega}}{\Gamma(\alpha)}\, d\omega = \frac{\lambda^\alpha\, \Gamma(Y_i +
\alpha)}{\Gamma(\alpha) \prod_j y_{ij}!} \prod_{j} (c_{ij}\upsilon_{ij})^{y_{ij}}\, \Big(\lambda +
\sum_j c_{ij}\upsilon_{ij}\Big)^{-(Y_i + \alpha)},$$

where $Y_i = \sum_j y_{ij}$. Moreover, $\omega_i \mid y_i, \upsilon_i \sim$
$\mathrm{Gamma}\big(\alpha + Y_i,\ \lambda + \sum_j c_{ij}\upsilon_{ij}\big)$. Setting all
$\upsilon_{ij} = 1$ gives the closed-form (negative multinomial) likelihood of the Poisson gamma
mixed model; the full NBGMM likelihood is the expectation of this expression over the
$\upsilon_{ij}$.

Source: L. He, J. Davila-Velderrain, T. S. Sumida, D. A. Hafler, M. Kellis and A. M. Kulminski,
"NEBULA is a fast negative binomial mixed model for differential or co-expression analysis of
large-scale multi-subject single-cell data", Communications Biology 4 (2021), Methods "Approximation
of marginal likelihood in NEBULA-LN", Eqs. (5)–(6), <https://doi.org/10.1038/s42003-021-02146-6>,
PMCID PMC8155058. -/
theorem_wanted conjugate_poisson_gamma_subject_likelihood (n d : ℕ)
    (π : Fin n → ℝ) (x : Fin n → Fin d → ℝ) (β : Fin d → ℝ)
    (α : ℝ) (b : ℝ) (ϕ : ℝ) (hπ : ∀ j, 0 < π j) (hα : 0 < α) (hb : 0 < b) (hϕ : 0 < ϕ)
    (v : Fin n → ℝ) (hv : ∀ j, 0 < v j) (y : Fin n → ℕ) :
    let c := fun j => π j * Real.exp (∑ k, x j k * β k)
    ((∫ ω in Set.Ioi (0 : ℝ),
        pooledLik (fun j => c j * v j) y ω * gammaPDFReal α b ω) =
      subjectLikelihoodClosedForm α b c v y) ∧
    (pooledMarginalLik α b (fun j => c j * v j) y =
      subjectLikelihoodClosedForm α b c v y) ∧
    (∀ ω : ℝ,
      pooledLik (fun j => c j * v j) y ω * gammaPDFReal α b ω /
          pooledMarginalLik α b (fun j => c j * v j) y =
        gammaPDFReal (α + (∑ j, y j : ℕ)) (b + ∑ j, c j * v j) ω) ∧
    (pooledMarginalLik α b c y =
      subjectLikelihoodClosedForm α b c (fun _ => 1) y) ∧
    ((∫ ω, ∏ j,
        (Domains.Biology.Omics.NBGammaOverdispersion.countKernel (c j) ϕ ω).real {y j}
        ∂gammaMeasure α b) =
      ∫ u : Fin n → ℝ, subjectLikelihoodClosedForm α b c u y
        ∂Measure.pi (fun _ : Fin n => gammaMeasure ϕ ϕ))

end WantedExt.Biology.ConjugatePoissonGammaWanted
