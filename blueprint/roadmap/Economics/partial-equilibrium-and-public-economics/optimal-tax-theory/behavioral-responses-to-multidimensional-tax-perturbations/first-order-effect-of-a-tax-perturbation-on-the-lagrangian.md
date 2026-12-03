# First-order effect of a tax perturbation on the Lagrangian

In the [multidimensional optimal income tax problem](../optimal-taxation-with-multiple-incomes-and-types/multidimensional-optimal-income-tax-problem.md), with multiplier $\lambda > 0$, let $T$ satisfy Assumption 1 of
[tax perturbations and revealed welfare weights](../optimal-taxation-with-multiple-incomes-and-types/tax-perturbations-and-revealed-welfare-weights.md), let $R$ be a thrice continuously differentiable direction, and suppose
that the hypotheses of [behavioral responses to a multidimensional tax perturbation](behavioral-responses-to-a-multidimensional-tax-perturbation.md)
hold for almost every type $\mathbf w$. Write $\widetilde U^R(\mathbf w, t)$ for the perturbed indirect utility and consider the perturbed Lagrangian

$$\widetilde{\mathcal L}^R(t) = \int_{\mathcal W}\Big\{T\big(\widetilde{\mathbf X}^R(\mathbf w, t)\big) - tR\big(\widetilde{\mathbf X}^R(\mathbf w, t)\big) + \frac{\Phi\big(\widetilde U^R(\mathbf w, t); \mathbf w\big)}{\lambda}\Big\} f(\mathbf w)\,d\mathbf w .$$

Suppose that the integrand is integrable at $t = 0$ and measurable in $\mathbf w$ for $t$ near $0$, that its $t$-derivative is measurable at $t = 0$, and
that there are a neighborhood $s$ of $0$ and an integrable $b$ such that, for almost every $\mathbf w$, the hypotheses of the behavioral responses
hold at $\mathbf w$ with $\widetilde{\mathbf X}^R(\mathbf w, t)$ continuously differentiable in $t$ on $s$, the integrand is differentiable in $t$ at every $t \in s$, and the
absolute value of its $t$-derivative is at most $b(\mathbf w) f(\mathbf w)$ for every $t \in s$. Then $\widetilde{\mathcal L}^R$ is differentiable at $0$, with

$$\widetilde{\mathcal L}^{R\prime}(0) = \int_{\mathcal W}\Big\{\Big[g(\mathbf w) - 1 + \sum_{i=1}^n T_{x_i}\big(\mathbf X(\mathbf w)\big)\frac{\partial X_i(\mathbf w)}{\partial\rho}\Big] R\big(\mathbf X(\mathbf w)\big)
+ \sum_{1 \le i, j \le n} T_{x_i}\big(\mathbf X(\mathbf w)\big)\frac{\partial X_i(\mathbf w)}{\partial\tau_j} R_{x_j}\big(\mathbf X(\mathbf w)\big)\Big\} f(\mathbf w)\,d\mathbf w .$$

## Proof

*Envelope.* For $t$ near $0$,

$$\widetilde U^R(\mathbf w, t) = \mathcal U\big(\sum_i \widetilde X_i - T(\widetilde{\mathbf X}) + tR(\widetilde{\mathbf X}), \widetilde{\mathbf X}; \mathbf w\big)$$

with $\widetilde{\mathbf X} = \widetilde{\mathbf X}^R(\mathbf w, t)$
continuously differentiable in $t$. By the [chain rule along a curve](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-along-a-curve.md) and the
[sum](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md) and [product](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md) rules,

$$\partial_t \widetilde U^R = \mathcal U_c R(\widetilde{\mathbf X}) + \sum_i \partial_t \widetilde X_i\,\big[\mathcal U_c (1 - T_{x_i} + tR_{x_i}) + \mathcal U_{x_i}\big] = \mathcal U_c R(\widetilde{\mathbf X}),$$

since the bracket vanishes by
the first-order conditions. At $t = 0$, $\Phi_u \mathcal U_c R/\lambda = g(\mathbf w) R(\mathbf X(\mathbf w))$.

*Integrand.* The $t$-derivative of $T(\widetilde{\mathbf X}) - tR(\widetilde{\mathbf X})$ at $0$ is

$$\sum_i T_{x_i}(\mathbf X)\,\partial_t \widetilde X^R_i(\mathbf w, 0) - R(\mathbf X).$$

Substituting the
decomposition of $\partial_t \widetilde X^R_i(\mathbf w, 0)$ from the behavioral responses gives the integrand of the formula.

*Integral.* For almost every $\mathbf w$ the integrand is differentiable at every $t \in s$ with derivative bounded by $b(\mathbf w) f(\mathbf w)$, by hypothesis,
and at $t = 0$ its derivative is the integrand computed above; with the stated measurability, [the parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
(with $H = \mathbb{R}$) gives the differentiability of $\widetilde{\mathcal L}^R$ at $0$ and the derivative as the integral of the $t$-derivative.

## Depends on

- [The multidimensional optimal income tax problem](../optimal-taxation-with-multiple-incomes-and-types/multidimensional-optimal-income-tax-problem.md)
- [Tax perturbations and revealed welfare weights](../optimal-taxation-with-multiple-incomes-and-types/tax-perturbations-and-revealed-welfare-weights.md)
- [Behavioral responses to a multidimensional tax perturbation](behavioral-responses-to-a-multidimensional-tax-perturbation.md)

## Proof depends on

- [Behavioral responses to a multidimensional tax perturbation](behavioral-responses-to-a-multidimensional-tax-perturbation.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Chain rule along a curve](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-along-a-curve.md)
- [Sum rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/sum-rule-for-derivatives.md)
- [Product rule for derivatives in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-rule-for-derivatives-in-a-normed-algebra.md)

## Sources

- Kevin Spiritus, Étienne Lehmann, Sander Renes and Floris T. Zoutman, "Optimal taxation with multiple incomes and types", *Theoretical Economics* 20(2) (2025), 543–581, <https://doi.org/10.3982/TE5479>, Section 3.1: the perturbed Lagrangian (10) and equation (11), with its derivation in Appendix A.3. The measurability
  and the integrable bound on the $t$-derivative, which the source uses without stating, are hypotheses here.
