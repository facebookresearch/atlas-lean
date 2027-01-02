# Hausman specification test asymptotic chi-square theorem

**Setting.** Let $\beta \in \mathbb{R}^k$ be a parameter, let $\hat\beta_0$ and $\hat\beta_1$ be two estimators computed from a sample of size $n$, and write $\hat q = \hat\beta_1 - \hat\beta_0$. Under a null hypothesis $H_0$ both estimators are consistent for $\beta$, while under the alternative $H_1$ the estimator $\hat\beta_1$ remains consistent and $\hat\beta_0$ converges in probability to a different constant, so that $\hat q$ has a nonzero probability limit.

**Theorem (Hausman).** Assume that under $H_0$:

1. **Joint asymptotic normality.**

    $$
    \sqrt{n}\begin{pmatrix} \hat\beta_0 - \beta \\ \hat\beta_1 - \beta \end{pmatrix} \xrightarrow{d} \mathcal{N}\!\left(0, \begin{bmatrix} V_0 & C \\ C^\top & V_1 \end{bmatrix}\right).
    $$

2. **Asymptotic efficiency of $\hat\beta_0$.** For every fixed $k \times k$ matrix $M$, the asymptotic variance of the estimator $\hat\beta_0 + M\hat q$ is at least $V_0$ in the positive semidefinite order.

Then the asymptotic covariance between $\sqrt{n}(\hat\beta_0 - \beta)$ and $\sqrt{n}\,\hat q$ is zero, $C = V_0$, and

$$
\sqrt{n}\,\hat q \xrightarrow{d} \mathcal{N}(0, V_1 - V_0).
$$

If moreover $V_1 - V_0$ is nonsingular and $\hat V_0 \to V_0$ and $\hat V_1 \to V_1$ in probability, then the Hausman statistic

$$
H = n\, \hat q^\top (\hat V_1 - \hat V_0)^{-1} \hat q ,
$$

set equal to $0$ on the event that $\hat V_1 - \hat V_0$ is singular, satisfies

$$
H \xrightarrow{d} \chi^2_k .
$$

## Depends on

- [Chi-square distribution](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)

## Proof depends on

- [Continuous mapping theorem on a Polish space](../../../Probability/convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous-2.md)
- [Convergence in distribution to a constant implies convergence in probability](../../../Probability/convergence-of-measures/slutsky-s-theorem-and-the-delta-method/tendsto-in-measure-of-tendsto-in-distrib.md)
- [Slutsky's theorem for a random matrix times a random vector](../../../Probability/convergence-of-measures/slutsky-s-theorem-and-the-delta-method/mul-vec-of-tendsto-in-measure-const.md)
- [Chi-square law of the inverse-covariance quadratic form](../../../Probability/linear-models-multivariate/chi-square-law-of-gaussian-projection-residuals/map-quad-form-multivariate-gaussian.md)

## Proof route

Let $S$ be the asymptotic covariance between $\sqrt{n}(\hat\beta_0 - \beta)$ and $\sqrt{n}\,\hat q$, so $S = C - V_0$, and let $V_q = V_1 - C - C^\top + V_0$ be the asymptotic variance of $\sqrt{n}\,\hat q$. For a fixed matrix $M$, the estimator $\hat\beta_0 + M\hat q$ is consistent under $H_0$ and has asymptotic variance

$$
V_0 + M S^\top + S M^\top + M V_q M^\top .
$$

Take $M = -tS$ with $t \gt 0$. The asymptotic variance becomes $V_0 - 2t\,SS^\top + t^2 S V_q S^\top$, and its trace minus $\operatorname{tr} V_0$ equals $-2t\operatorname{tr}(SS^\top) + t^2 \operatorname{tr}(S V_q S^\top)$. If $S \ne 0$ then $\operatorname{tr}(SS^\top) \gt 0$, so this is negative for small $t$, and the difference from $V_0$ cannot be positive semidefinite, contradicting efficiency. Hence $S = 0$, so $C = V_0$ and $V_q = V_1 - V_0$; the limit of $\sqrt{n}\,\hat q$ follows from the continuous mapping theorem applied to the joint limit and the linear map $(x_0, x_1) \mapsto x_1 - x_0$.

For the statistic, let $Z \sim \mathcal{N}(0, \Sigma)$ with $\Sigma = V_1 - V_0$ positive definite, so that $Z^\top \Sigma^{-1} Z \sim \chi^2_k$ by the chi-square law of the inverse-covariance quadratic form. Since $\hat V_1 - \hat V_0 \xrightarrow{d} \Sigma$ and matrix inversion is continuous at the nonsingular matrix $\Sigma$ (hence $\delta_\Sigma$-almost everywhere), the Polish-space continuous mapping theorem gives $(\hat V_1 - \hat V_0)^{-1} \xrightarrow{d} \Sigma^{-1}$ (with the singular event having vanishing probability), and convergence in distribution to a constant implies $(\hat V_1 - \hat V_0)^{-1} \to \Sigma^{-1}$ in probability. Slutsky's theorem, applied to the stacked matrix $\begin{bmatrix} I_k \\ (\hat V_1 - \hat V_0)^{-1} \end{bmatrix}$ times $\sqrt{n}\,\hat q$, gives the joint limit $(Z, \Sigma^{-1}Z)$, and the continuous mapping theorem applied to the inner product of the two blocks yields $H \xrightarrow{d} Z^\top \Sigma^{-1} Z \sim \chi^2_k$.

## Remarks

- In Hausman (1978) the zero-covariance conclusion is Lemma 2.1, the resulting identity that the asymptotic variance of $\sqrt{n}\,\hat q$ is $V_1 - V_0$ is Corollary 2.6, and the $\chi^2_k$ limit of the statistic is Theorem 2.1.
- A leading application takes $\hat\beta_0$ to be ordinary least squares and $\hat\beta_1$ an instrumental-variable estimator of a structural equation of a linear simultaneous equations model, so that $H_0$ is exogeneity of the right-hand variables of that equation.
- When $V_1 - V_0$ is singular, the statistic is formed with a generalized inverse. Andrews (1987) gives a necessary and sufficient condition under which a quadratic form with a generalized-inverse weighting matrix converges to a chi-square law, and the result covers Hausman tests with singular limiting covariance matrices.

## Sources

- J. A. Hausman, "Specification Tests in Econometrics", *Econometrica* 46(6):1251–1271, 1978, [doi:10.2307/1913827](https://doi.org/10.2307/1913827).
- Donald W. K. Andrews, "Asymptotic Results for Generalized Wald Tests", *Econometric Theory* 3(3):348–358, 1987.
