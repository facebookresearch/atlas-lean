/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.HierarchicalCountPooled
public import Domains.Biology.Omics.NBGammaOverdispersion
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Integral.Pi
import MathlibExt.Probability.Distributions.Gamma

/-!
# Conjugate Poisson–gamma subject likelihood

The subject likelihood conditional on positive cell effects has a closed form, with a gamma
posterior. Integrating independent gamma cell effects gives the full mixed-model likelihood.

## References

L. He, J. Davila-Velderrain, T. S. Sumida, D. A. Hafler, M. Kellis and
A. M. Kulminski, "NEBULA is a fast negative binomial mixed model for differential or
co-expression analysis of large-scale multi-subject single-cell data", Communications
Biology 4, 629 (2021), Methods, "Approximation of marginal likelihood in NEBULA-LN",
Eqs. (5)–(6), https://doi.org/10.1038/s42003-021-02146-6.
-/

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

private lemma pooled_closedForm {n : ℕ} {α b : ℝ} (hα : 0 < α) (hb : 0 < b)
    (c v : Fin n → ℝ) (y : Fin n → ℕ) (hs : ∀ j, 0 < c j * v j) :
    pooledMarginalLik α b (fun j => c j * v j) y =
      subjectLikelihoodClosedForm α b c v y := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · have := isProbabilityMeasure_gammaMeasure hα hb
    suffices h : 1 = b ^ α * b ^ (-α) by
      simpa [pooledMarginalLik, pooledLik, subjectLikelihoodClosedForm,
        (Real.Gamma_pos_of_pos hα).ne'] using h
    rw [Real.rpow_neg hb.le]
    exact (mul_inv_cancel₀ (Real.rpow_pos_of_pos hb α).ne').symm
  have hS : 0 < ∑ j, c j * v j := Finset.sum_pos (fun j _ => hs j) Finset.univ_nonempty
  have hbs : 0 < b + ∑ j, c j * v j := add_pos hb hS
  rw [pooledMarginalLik_eq_multinomialReal_mul α b hs,
    multinomialReal_eq_factorial_div rfl,
    MathlibExt.Biology.Omics.HierarchicalCount.marginalLik_eq hα hb hS.le]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  unfold subjectLikelihoodClosedForm
  rw [add_comm ((∑ j, y j : ℕ) : ℝ) α, ProbabilityTheory.Gamma_add_nat_eq hα,
    Real.rpow_neg hbs.le]
  have hG := (Real.Gamma_pos_of_pos hα).ne'
  have hP : (∏ j, ((y j)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hY : ((∑ j, y j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hSK := pow_ne_zero (∑ j, y j) hS.ne'
  have hR := (Real.rpow_pos_of_pos hbs (α + (∑ j, y j : ℕ))).ne'
  push_cast
  field_simp

private lemma pooled_density_integral {n : ℕ} {α b : ℝ} (hα : 0 < α) (hb : 0 < b)
    (s : Fin n → ℝ) (y : Fin n → ℕ) :
    (∫ ω in Set.Ioi (0 : ℝ), pooledLik s y ω * gammaPDFReal α b ω) =
      pooledMarginalLik α b s y := by
  rw [pooledMarginalLik, integral_gammaMeasure_eq_integral_smul,
    ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards [] with ω
  by_cases hω : 0 ≤ ω <;>
    simp [Set.indicator, hω, toReal_gammaPDF hα hb, gammaPDFReal, mul_comm]

private lemma ae_positive_gamma (a b : ℝ) : ∀ᵐ r ∂gammaMeasure a b, 0 < r := by
  have : NullSingletonClass (gammaMeasure a b) := by
    dsimp [gammaMeasure]
    infer_instance
  filter_upwards [ae_nonneg_gammaMeasure a b, (gammaMeasure a b).ae_ne 0] with r hr hr0
  exact lt_of_le_of_ne hr hr0.symm

private lemma poisson_bounds {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ MathlibExt.Biology.Omics.HierarchicalCount.poissonExposureLik s k r ∧
      MathlibExt.Biology.Omics.HierarchicalCount.poissonExposureLik s k r ≤ 1 := by
  have hz := mul_nonneg hs hr
  unfold MathlibExt.Biology.Omics.HierarchicalCount.poissonExposureLik
  refine ⟨by positivity, ?_⟩
  rw [mul_div_assoc]
  calc
    _ ≤ Real.exp (-(s * r)) * Real.exp (s * r) :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (s * r) hz k) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

private lemma joint_integrable {n : ℕ} {α b ϕ : ℝ} (hα : 0 < α) (hb : 0 < b)
    (hϕ : 0 < ϕ) (c : Fin n → ℝ) (hc : ∀ j, 0 < c j) (y : Fin n → ℕ) :
    Integrable (fun p : ℝ × (Fin n → ℝ) => pooledLik (fun j => c j * p.2 j) y p.1)
      ((gammaMeasure α b).prod (Measure.pi (fun _ : Fin n => gammaMeasure ϕ ϕ))) := by
  have := isProbabilityMeasure_gammaMeasure hα hb
  have := isProbabilityMeasure_gammaMeasure hϕ hϕ
  have hU : ∀ᵐ u : Fin n → ℝ ∂Measure.pi (fun _ : Fin n => gammaMeasure ϕ ϕ),
      ∀ j, 0 ≤ u j :=
    Filter.eventually_all.mpr fun j => Measure.tendsto_eval_ae_ae.eventually
      (ae_nonneg_gammaMeasure ϕ ϕ)
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × (Fin n → ℝ) => pooledLik (fun j => c j * p.2 j) y p.1)
      ((gammaMeasure α b).prod (Measure.pi (fun _ : Fin n => gammaMeasure ϕ ϕ))) := by
    unfold pooledLik MathlibExt.Biology.Omics.HierarchicalCount.poissonExposureLik
    fun_prop
  apply Integrable.of_bound hmeas 1
  have hr : ∀ᵐ p : ℝ × (Fin n → ℝ)
      ∂(gammaMeasure α b).prod (Measure.pi (fun _ : Fin n => gammaMeasure ϕ ϕ)),
      0 ≤ p.1 := Measure.quasiMeasurePreserving_fst.ae (ae_nonneg_gammaMeasure α b)
  have hu : ∀ᵐ p : ℝ × (Fin n → ℝ)
      ∂(gammaMeasure α b).prod (Measure.pi (fun _ : Fin n => gammaMeasure ϕ ϕ)),
      ∀ j, 0 ≤ p.2 j := Measure.quasiMeasurePreserving_snd.ae hU
  filter_upwards [hr, hu] with p hr hu
  have hn : 0 ≤ pooledLik (fun j => c j * p.2 j) y p.1 :=
    Finset.prod_nonneg fun j _ => (poisson_bounds (mul_nonneg (hc j).le (hu j)) hr (y j)).1
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact Finset.prod_le_one₀
    (fun j _ => (poisson_bounds (mul_nonneg (hc j).le (hu j)) hr (y j)).1)
    (fun j _ => (poisson_bounds (mul_nonneg (hc j).le (hu j)) hr (y j)).2)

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
public theorem conjugate_poisson_gamma_subject_likelihood (n d : ℕ)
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
    := by
  let c := fun j => π j * Real.exp (∑ k, x j k * β k)
  have hc : ∀ j, 0 < c j := fun j => mul_pos (hπ j) (Real.exp_pos _)
  have hs : ∀ j, 0 < c j * v j := fun j => mul_pos (hc j) (hv j)
  have hm := pooled_closedForm hα hb c v y hs
  refine ⟨(pooled_density_integral hα hb _ y).trans hm, hm,
    fun ω => pooledPosterior_eq_gammaPDFReal hα hb hs y ω, ?_, ?_⟩
  · simpa only [mul_one] using pooled_closedForm hα hb c (fun _ => 1) y
      (fun j => by simpa only [mul_one] using hc j)
  · have := isProbabilityMeasure_gammaMeasure hα hb
    have := isProbabilityMeasure_gammaMeasure hϕ hϕ
    let ν := Measure.pi (fun _ : Fin n => gammaMeasure ϕ ϕ)
    calc
      _ = ∫ ω, ∫ u : Fin n → ℝ, pooledLik (fun j => c j * u j) y ω ∂ν
          ∂gammaMeasure α b := by
        apply integral_congr_ae
        filter_upwards [ae_nonneg_gammaMeasure α b] with ω hω
        simp only [pooledLik]
        change (∏ j, (Domains.Biology.Omics.NBGammaOverdispersion.countKernel
          (c j) ϕ ω).real {y j}) =
          ∫ u : Fin n → ℝ, ∏ j,
            MathlibExt.Biology.Omics.HierarchicalCount.poissonExposureLik
              (c j * u j) (y j) ω ∂Measure.pi (fun _ : Fin n => gammaMeasure ϕ ϕ)
        rw [integral_fintype_prod_eq_prod
          (μ := fun _ : Fin n => gammaMeasure ϕ ϕ)
          (fun j u => MathlibExt.Biology.Omics.HierarchicalCount.poissonExposureLik
            (c j * u) (y j) ω)]
        apply Finset.prod_congr rfl
        intro j _
        rw [Domains.Biology.Omics.NBGammaOverdispersion.countKernel_apply (hc j).le hω,
          negBinomialMeasure_real_singleton hϕ (mul_nonneg (hc j).le hω)]
        have hmarg := MathlibExt.Biology.Omics.HierarchicalCount.marginalLik_eq_negBinomialReal
          hϕ hϕ (mul_nonneg (hc j).le hω) (y j)
        rw [mul_div_cancel_right₀ _ hϕ.ne'] at hmarg
        rw [← hmarg, MathlibExt.Biology.Omics.HierarchicalCount.marginalLik]
        apply integral_congr_ae
        filter_upwards [] with u
        simp only [MathlibExt.Biology.Omics.HierarchicalCount.poissonExposureLik,
          show c j * ω * u = c j * u * ω by ring]
      _ = ∫ u : Fin n → ℝ, pooledMarginalLik α b (fun j => c j * u j) y ∂ν :=
        integral_integral_swap (joint_integrable hα hb hϕ c hc y)
      _ = _ := by
        apply integral_congr_ae
        have hU : ∀ᵐ u : Fin n → ℝ ∂ν, ∀ j, 0 < u j :=
          Filter.eventually_all.mpr fun j => Measure.tendsto_eval_ae_ae.eventually
            (ae_positive_gamma ϕ ϕ)
        filter_upwards [hU] with u hu
        exact pooled_closedForm hα hb c u y (fun j => mul_pos (hc j) (hu j))

end WantedExt.Biology.ConjugatePoissonGammaWanted
