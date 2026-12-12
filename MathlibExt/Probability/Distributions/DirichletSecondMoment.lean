/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.DirichletMultinomialMarginal

/-!
# Second moments of the Dirichlet distribution

For positive parameters $\alpha = (\alpha_0, \dots, \alpha_n)$ with sum $\alpha_\Sigma$, a random
vector $\theta$ with the Dirichlet distribution $\mathrm{Dir}(\alpha)$ has
$\mathbb E[\theta_i\theta_j] = \alpha_i(\alpha_j + [j = i])/(\alpha_\Sigma(\alpha_\Sigma + 1))$,
where $[j = i]$ is $1$ if $j = i$ and $0$ otherwise (`lintegral_mul_dirichletMeasure`).

## Implementation notes

The moment is the Dirichlet integral of $\theta_i\theta_j$, `lintegral_prod_pow_dirichletMeasure`
with the counts $e_i + e_j$, and two Pólya updates of the marginal likelihood
(`dirichletMarginal_add_indicator`) evaluate it. Its diagonal case is the private
`lintegral_sq_dirichletMeasure` of `MathlibExt.Probability.Distributions.DirichletMultinomial`.

## References

* L. Cecconi, A. Gandolfi and C. C. A. Sastri, "A new estimator for the number of species in a
  population", arXiv:0804.1030v1 (2008), Appendix 1, Lemmas 7.1–7.2: the case
  $\alpha_i = m_i + \lambda$ with natural numbers $m_i$ and $\lambda \ge 1$.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal

/-- **Second moments of the Dirichlet distribution.** Let
$\alpha = (\alpha_0, \dots, \alpha_n) \in \mathbb R^{n+1}$ have positive entries, with sum
$\alpha_\Sigma = \sum_{l=0}^{n} \alpha_l$. For all $i$ and $j$, a random vector $\theta$ with the
Dirichlet distribution $\mathrm{Dir}(\alpha)$ has

$$\mathbb E[\theta_i\theta_j]
  = \frac{\alpha_i(\alpha_j + [j = i])}{\alpha_\Sigma(\alpha_\Sigma + 1)},$$

where $[j = i]$ is $1$ if $j = i$ and $0$ otherwise.

Formally the left side is the integral of $\max(\theta_i, 0)\max(\theta_j, 0)$ with respect to
$\mathrm{Dir}(\alpha)$, which is the mean of $\theta_i\theta_j$ as $\theta_i > 0$ and $\theta_j > 0$
almost surely.

Source: derived here from the Dirichlet integral. L. Cecconi, A. Gandolfi and C. C. A. Sastri, "A
new estimator for the number of species in a population", arXiv:0804.1030v1 (2008), Appendix 1,
Lemmas 7.1–7.2, state the case $\alpha_i = m_i + \lambda$ with natural numbers $m_i$ and
$\lambda \ge 1$. -/
theorem lintegral_mul_dirichletMeasure {n : ℕ} {α : Fin (n + 1) → ℝ} (hα : ∀ i, 0 < α i)
    (i j : Fin (n + 1)) :
    ∫⁻ θ, ENNReal.ofReal (θ i) * ENNReal.ofReal (θ j) ∂dirichletMeasure α =
      ENNReal.ofReal (α i * (α j + if j = i then 1 else 0) /
        ((∑ l, α l) * (∑ l, α l + 1))) := by
  classical
  set c₁ : Fin (n + 1) → ℕ := fun l => (fun _ => 0) l + if l = i then 1 else 0 with hc₁
  set c₂ : Fin (n + 1) → ℕ := fun l => c₁ l + if l = j then 1 else 0 with hc₂
  have hprod : ∀ θ : Fin (n + 1) → ℝ,
      ∏ l, ENNReal.ofReal (θ l) ^ c₂ l = ENNReal.ofReal (θ i) * ENNReal.ofReal (θ j) := by
    intro θ
    simp only [hc₂, hc₁, zero_add, pow_add, Finset.prod_mul_distrib]
    simp [pow_ite, Finset.prod_ite_eq']
  have hfun : (fun θ : Fin (n + 1) → ℝ => ENNReal.ofReal (θ i) * ENNReal.ofReal (θ j)) =
      fun θ => ∏ l, ENNReal.ofReal (θ l) ^ c₂ l := funext fun θ => (hprod θ).symm
  rw [hfun, lintegral_prod_pow_dirichletMeasure hα c₂, hc₂,
    dirichletMarginal_add_indicator hα, hc₁, dirichletMarginal_add_indicator hα,
    dirichletMarginal_zero hα]
  have hA : 0 < ∑ l, α l := Finset.sum_pos (fun l _ => hα l) Finset.univ_nonempty
  congr 1
  simp only [Nat.cast_zero, add_zero, Finset.sum_const_zero, Nat.cast_ite, Nat.cast_one, zero_add,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

end ProbabilityTheory
