# Liang-Wu theorem: two-stage local-polynomial pseudo-least-squares estimators of ODE parameters are consistent and asymptotically normal

Estimating ODE parameters by first smoothing the trajectory and its derivative with local polynomials and then regressing gives consistent, asymptotically normal estimators, analysed as a measurement-error regression.

Let $x'(t)=F(t,x(t);\theta)$, with $F$ smooth and $\theta$ in a compact set, observed as $y_j=x(t_j)+\varepsilon_j$ on a design with density bounded away from zero, with independent errors of mean zero and finite variance. Let $\hat x$ and $\hat x'$ be local polynomial estimators with bandwidth $h$, and let $\hat\theta$ minimize $\sum_j|\hat x'(t_j)-F(t_j,\hat x(t_j);\theta)|^2$ over interior design points. Assume identifiability and a nonsingular Hessian of the limiting criterion at $\theta_0$.

**Theorem (Liang and Wu, 2008).** Under the hypotheses above, if $h\to0$ and $nh^3\to\infty$ with the further rate conditions of the source, then $\hat\theta$ is consistent and asymptotically normal, with explicit bias and variance terms coming from the errors in $\hat x$ and $\hat x'$:

$$
\hat\theta-\theta_0=b_n+V_n^{1/2}Z_n,\qquad Z_n\xrightarrow{d}\mathcal N(0,I),\ \ b_n\to0,\ V_n\to0 .
$$

Treating $\hat x$ as a regressor measured with error explains the bias, as in errors-in-variables regression; the source also gives a refined estimator correcting it.

## Depends on

None.

## Proof depends on

- [Attenuation of the naive least-squares slope, in probability](../../../../Probability/linear-models-multivariate/ordinary-least-squares/errors-in-variables-attenuation-of-the-ols-slope/tendsto-in-measure-ols-slope-attenuation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Local polynomial estimators of the trajectory and its derivative and their uniform rates.
2. Pseudo-least-squares criterion as an errors-in-variables regression.
3. Consistency and asymptotic normality with explicit bias and variance.
4. Bias-corrected estimator.

## Sources

- [H. Liang and H. Wu, *Parameter estimation for differential equation models using a framework of measurement error in regression models*, Journal of the American Statistical Association 103(484) (2008), 1570-1583.](https://doi.org/10.1198/016214508000000797)
