# Prasad-Rao second-order MSE estimation for empirical BLUP

For small-area models, the mean squared error of the empirical BLUP decomposes into three terms up to $o(m^{-1})$, and a simple plug-in estimator with the third term doubled is second-order unbiased.

Let $y_i=\theta_i+e_i$, $\theta_i=x_i^\top\beta+v_i$, $i=1,\dots,m$, with independent $v_i\sim N(0,A)$, $A>0$, independent $e_i\sim N(0,D_i)$, known $D_i$ bounded away from $0$ and $\infty$, bounded covariates with $\sum_ix_ix_i^\top/m$ converging to a positive definite matrix, let $\hat A=\max\{0,(\sum_i\hat r_i^2-\sum_iD_i(1-h_{ii}))/(m-p)\}$ be the Prasad–Rao moment estimator from ordinary least-squares residuals $\hat r_i$ and leverages $h_{ii}$, and let $\hat\theta_i=x_i^\top\hat\beta+\hat\gamma_i(y_i-x_i^\top\hat\beta)$ with $\hat\gamma_i=\hat A/(\hat A+D_i)$ and $\hat\beta$ the weighted least-squares estimator at $\hat A$.

**Theorem (Prasad and Rao, 1990).** Under the hypotheses above, as $m\to\infty$,

$$
\mathrm{MSE}(\hat\theta_i)=g_{1i}(A)+g_{2i}(A)+g_{3i}(A)+o(m^{-1}),\qquad \mathbb{E}\bigl[g_{1i}(\hat A)+g_{2i}(\hat A)+2g_{3i}(\hat A)\bigr]=\mathrm{MSE}(\hat\theta_i)+o(m^{-1}),
$$

where $g_{1i}=AD_i/(A+D_i)$, $g_{2i}=\bigl(D_i/(A+D_i)\bigr)^2x_i^\top\bigl(\sum_jx_jx_j^\top/(A+D_j)\bigr)^{-1}x_i$ and $g_{3i}=D_i^2(A+D_i)^{-3}\cdot2m^{-2}\sum_j(A+D_j)^2$, the last factor being the asymptotic variance of $\hat A$.

## Depends on

None.

## Proof depends on

- [Minimality of the best linear unbiased predictor](../../../../Probability/linear-models-multivariate/generalized-least-squares/blup-mse-minimality.md)
- [Henderson's mixed-model equations](../../../../Probability/linear-models-multivariate/generalized-least-squares/is-mmesolution-iff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Small-area mixed models and EBLUP.
2. Taylor expansion of MSE in estimated variance components.
3. Second-order unbiased MSE estimator.

## Sources

- [N. G. N. Prasad and J. N. K. Rao, *The estimation of the mean squared error of small-area estimators*, Journal of the American Statistical Association 85 (1990), 163-171](https://doi.org/10.1080/01621459.1990.10475320)
