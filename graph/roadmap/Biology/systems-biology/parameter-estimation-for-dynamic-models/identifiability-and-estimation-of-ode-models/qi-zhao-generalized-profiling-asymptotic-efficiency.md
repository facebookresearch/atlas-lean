# Qi-Zhao theorem: generalized profiling estimators of ODE parameters are consistent and asymptotically efficient

The generalized profiling estimator of ODE parameters, which fits a spline penalized by the ODE residual, is root-n consistent, asymptotically normal and efficient when the smoothing parameter grows suitably with the sample size.

Let $x'(t)=F(x(t),t;\theta)$ on $[0,T]$ with $\theta$ in a compact set and $F$ sufficiently smooth, observed as $y_j=x(t_j)+\varepsilon_j$ with independent errors of mean zero and finite variance. For a smoothing parameter $\lambda$, let $\hat x_\theta$ minimize $\sum_j|y_j-x(t_j)|^2+\lambda\int_0^T|x'-F(x,t;\theta)|^2dt$ over a spline space, and let $\hat\theta$ minimize $\sum_j|y_j-\hat x_\theta(t_j)|^2$. Assume identifiability and nonsingularity of the information matrix of the nonlinear least-squares problem at the true $\theta_0$.

**Theorem (Qi and Zhao, 2010).** Under the hypotheses above, if $\lambda\to\infty$ at the rate specified in the source and the spline space is refined suitably, then $\hat\theta$ is consistent and:

$$
\sqrt n\,(\hat\theta-\theta_0)\ \xrightarrow{d}\ \mathcal N\bigl(0,\Sigma\bigr),\qquad \Sigma=\text{the asymptotic covariance of nonlinear least squares with exact ODE solutions}.
$$

Thus generalized profiling loses no asymptotic efficiency relative to the estimator that solves the ODE exactly at each step, while avoiding repeated numerical integration.

## Depends on

None.

## Proof depends on

- [Cramér–Rao inequality](../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/cramer-rao.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Generalized profiling: inner penalized spline fit and outer parameter optimization.
2. Approximation error of the penalized spline to the true ODE solution as $\lambda\to\infty$.
3. Asymptotic expansion of the profiled estimating equation.
4. Asymptotic normality and efficiency relative to exact nonlinear least squares.

## Sources

- [X. Qi and H. Zhao, *Asymptotic efficiency and finite-sample properties of the generalized profiling estimation of parameters in ordinary differential equations*, Annals of Statistics 38(1) (2010), 435-481.](https://doi.org/10.1214/09-AOS724)
