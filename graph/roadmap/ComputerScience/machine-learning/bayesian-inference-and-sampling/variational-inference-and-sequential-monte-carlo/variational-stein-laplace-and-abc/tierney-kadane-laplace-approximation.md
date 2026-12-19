# Tierney-Kadane fully exponential Laplace approximation

Approximating both numerator and denominator of a posterior expectation by Laplace's method around their own modes gives relative error of order one over n squared, an order better than the standard expansion.

**Theorem (Tierney–Kadane).** Let $\theta\in\mathbb{R}^d$, let $L_n(\theta)=n^{-1}\bigl(\ell_n(\theta)+\log\pi(\theta)\bigr)$ be the scaled log posterior, and let $g>0$ be smooth with $L_n^\ast=L_n+n^{-1}\log g$. Suppose $L_n$ and $L_n^\ast$ are six times continuously differentiable with derivatives bounded uniformly in $n$ near their unique interior maximizers $\hat\theta$, $\hat\theta^\ast$, that $-\nabla^2L_n(\hat\theta)$ and $-\nabla^2L_n^\ast(\hat\theta^\ast)$ are positive definite uniformly in $n$, and that the contributions outside neighbourhoods of the maximizers are exponentially small. Then

$$
E[g(\theta)\mid X]=\frac{\int e^{nL_n^\ast}}{\int e^{nL_n}}=\Bigl(\frac{\det\Sigma^\ast}{\det\Sigma}\Bigr)^{1/2}\exp\Bigl(n\bigl(L_n^\ast(\hat\theta^\ast)-L_n(\hat\theta)\bigr)\Bigr)\bigl(1+O(n^{-2})\bigr),
$$

with $\Sigma=(-\nabla^2L_n(\hat\theta))^{-1}$ and $\Sigma^\ast=(-\nabla^2L_n^\ast(\hat\theta^\ast))^{-1}$, whereas the first-order approximation $g(\hat\theta)$ has error $O(n^{-1})$. Analogous $O(n^{-2})$ approximations hold for posterior variances and marginal posterior densities.

The $n^{-1}$ terms of the two Laplace expansions are equal to leading order and cancel in the ratio; this cancellation is why $g$ must be positive, or be shifted by a constant first.

## Expansion

Prove the multivariate Laplace expansion $\int e^{nh}=e^{nh(\hat x)}(2\pi/n)^{d/2}\det(-\nabla^2h(\hat x))^{-1/2}(1+c_1(h)/n+O(n^{-2}))$ with an explicit $c_1$ in terms of third and fourth derivatives at the maximizer. Show that $c_1(L_n^\ast)-c_1(L_n)=O(n^{-1})$ because $L_n^\ast-L_n=O(n^{-1})$ and the maximizers differ by $O(n^{-1})$. Take the ratio and collect terms; derive the variance and marginal-density versions similarly.

## Depends on

- [Bayesian information criterion](../../../../../Probability/statistical-estimation/likelihood-and-maximum-likelihood-estimators/bic.md)

## Proof depends on

- [Bayesian information criterion](../../../../../Probability/statistical-estimation/likelihood-and-maximum-likelihood-estimators/bic.md)
- [Bayes posterior](../../bayes-rule/bayes-posterior.md)

## Sources

- L. Tierney and J. B. Kadane, *Accurate approximations for posterior moments and marginal densities*, Journal of the American Statistical Association 81(393) (1986), 82–86, <https://doi.org/10.1080/01621459.1986.10478240>.
