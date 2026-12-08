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

/-- **Conjugate Poisson–gamma subject likelihood.** For finitely many cells, let
`c j = π j * exp (∑ k, x j k * β k)`, with positive library sizes `π j`, and let the
subject effect have gamma shape `α > 0` and rate `b > 0`. Conditional on the subject effect `ω`
and the positive cell effects `v j`, the counts are independent Poisson with means `ω * c j * v j`.
Writing `Y = ∑ j, y j`, integrating out `ω` gives
`b^α Γ(Y + α) / (Γ(α) ∏ j, y j!) * ∏ j, (c j * v j)^(y j) *
(b + ∑ j, c j * v j)^(-(Y + α))`. The normalized likelihood times prior density
is the gamma density with shape `α + Y` and rate `b + ∑ j, c j * v j`.

Setting every cell effect to one gives the Poisson–gamma mixed model's negative
multinomial likelihood. For independent cell effects with gamma shape and rate `ϕ > 0`,
independent of the subject effect, the full negative binomial–gamma mixed model likelihood
is the expectation of this closed form over their product gamma law. Its conditional
negative binomial masses reuse `Domains.Biology.Omics.NBGammaOverdispersion.countKernel`.
The Poisson products and subject marginal reuse `pooledLik` and `pooledMarginalLik`;
the posterior is the instance of `pooledPosterior_eq_gammaPDFReal` at exposures `c j * v j`.
Positive library sizes and conditioned effects are the model's support conditions.
Empty cell vectors are allowed, giving likelihood one and the prior as posterior.

Source: L. He, J. Davila-Velderrain, T. S. Sumida, D. A. Hafler, M. Kellis and
A. M. Kulminski, "NEBULA is a fast negative binomial mixed model for differential or
co-expression analysis of large-scale multi-subject single-cell data", Communications
Biology 4, 629 (2021), Methods, "Approximation of marginal likelihood in NEBULA-LN",
Eqs. (5)–(6), https://doi.org/10.1038/s42003-021-02146-6. -/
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
