# Debiased Lasso confidence intervals in high dimensions

Correcting the Lasso with a nodewise-regression estimate of the precision matrix yields coordinates that are asymptotically normal at rate $\sqrt{n}$, giving asymptotically optimal confidence intervals in high dimensions.

Let $Y = X\beta^0 + \varepsilon$ with rows of $X \in \mathbb{R}^{n \times p}$ i.i.d. $N(0, \Sigma)$, $\varepsilon \sim N(0, \sigma^2I_n)$ independent of $X$, $\hat\Sigma = X^\top X/n$, $\Theta = \Sigma^{-1}$, $s_0 = |\operatorname{supp}\beta^0|$ and $s_j$ the number of nonzero off-diagonal entries in row $j$ of $\Theta$. Assume $\lambda_{\min}(\Sigma) \ge c > 0$ and $\max_j\Sigma_{jj} = O(1)$. Let $\hat\beta$ be the Lasso with $\lambda \asymp \sqrt{\log p/n}$, let $\hat\Theta$ be the nodewise-Lasso inverse with tuning $\lambda_j \asymp \sqrt{\log p/n}$, and $\hat b = \hat\beta + \hat\Theta X^\top(Y - X\hat\beta)/n$.

**Theorem (van de Geer-Buhlmann-Ritov-Dezeure).** If $s_0 = o(\sqrt n/\log p)$ and $\max_js_j = o(n/\log p)$, then

$$
\sqrt n(\hat b - \beta^0) = W + \Delta, \qquad W \mid X \sim N\big(0, \sigma^2\hat\Theta\hat\Sigma\hat\Theta^{\top}\big), \qquad \|\Delta\|_\infty = o_P(1),
$$

and $\max_j|(\hat\Theta\hat\Sigma\hat\Theta^\top)_{jj} - \Theta_{jj}| = o_P(1)$, uniformly over $s_0$-sparse $\beta^0$. Consequently, with a consistent estimator $\hat\sigma$, the intervals $\hat b_j \pm z_{1-\alpha/2}\hat\sigma\sqrt{(\hat\Theta\hat\Sigma\hat\Theta^\top)_{jj}/n}$ have asymptotic coverage $1 - \alpha$ uniformly over such $\beta^0$, and the estimator is asymptotically efficient in this Gaussian model. A sub-Gaussian (non-Gaussian) extension under additional sparsity and boundedness conditions is Theorem 2.4 of the source and is not restated here.

## Expansion

Write $\sqrt{n}(\hat b - \beta^0) = \hat\Theta X^\top\varepsilon/\sqrt{n} + \sqrt{n}(I - \hat\Theta\hat\Sigma)(\hat\beta - \beta^0)$; the first term is the Gaussian $W$, and the second is bounded by $\sqrt{n}\,\|\hat\Theta\hat\Sigma - I\|_\infty\|\hat\beta - \beta^0\|_1 = \sqrt{n}\cdot O_P(\sqrt{\log p/n})\cdot O_P(s_0\sqrt{\log p/n})$, which is $o_P(1)$ under the sparsity condition. Nodewise regression gives the KKT bound on $\hat\Theta\hat\Sigma - I$ and the convergence of the variance. A good expansion adds pages for nodewise Lasso estimation of the precision matrix and the bias decomposition.

## Depends on

- [Lagrangian Lasso objective](../../../../../Probability/linear-models-multivariate/lasso-error-bounds-under-restricted-eigenvalues/lasso-objective.md)
- [$\ell_2$-error bound for the Lagrangian Lasso](../../../../../Probability/linear-models-multivariate/lasso-error-bounds-under-restricted-eigenvalues/lasso-l2-error-le.md)

## Proof depends on

- [$\ell_2$-error bound for the Lagrangian Lasso](../../../../../Probability/linear-models-multivariate/lasso-error-bounds-under-restricted-eigenvalues/lasso-l2-error-le.md)
- [Restricted eigenvalue condition](../../../../../Probability/linear-models-multivariate/lasso-error-bounds-under-restricted-eigenvalues/restricted-eigenvalue.md)
- [Fast rate for the Lasso prediction error](../../../../../Probability/linear-models-multivariate/lasso-error-bounds-under-restricted-eigenvalues/lasso-prediction-error-le-fast.md)

## Sources

- Sara van de Geer, Peter Buhlmann, Ya'acov Ritov, Ruben Dezeure, *On asymptotically optimal confidence regions and tests for high-dimensional models*, Annals of Statistics 42(3) (2014), Theorems 2.2 and 2.4 and Section 2 (asymptotic normality and efficiency of the de-sparsified Lasso). <https://doi.org/10.1214/14-aos1221>
