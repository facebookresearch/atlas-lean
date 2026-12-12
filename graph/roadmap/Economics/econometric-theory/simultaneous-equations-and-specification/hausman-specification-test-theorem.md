# Hausman Specification Test Asymptotic Chi-Square Theorem

**Setting.** Let $\beta \in \mathbb{R}^k$ be a parameter and let $\hat\beta_0$ and $\hat\beta_1$ be two estimators computed from a sample of size $n$. Under a null hypothesis $H_0$ (for instance, exogeneity of regressors in a structural equation of a simultaneous equations model), both estimators are consistent, while under the alternative $H_1$ the estimator $\hat\beta_1$ remains consistent and $\hat\beta_0$ is inconsistent, so that $\hat q$ has a nonzero probability limit. Write $\hat q = \hat\beta_1 - \hat\beta_0$.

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

If moreover $\hat V_0 \to V_0$ and $\hat V_1 \to V_1$ in probability and $\operatorname{rank}(\hat V_1 - \hat V_0) = r = \operatorname{rank}(V_1 - V_0)$ with probability tending to one, then the Hausman statistic satisfies

$$
H = n\, \hat q^\top (\hat V_1 - \hat V_0)^{+} \hat q \xrightarrow{d} \chi^2_r ,
$$

where $(\cdot)^{+}$ denotes the Moore–Penrose inverse. When $V_1 - V_0$ is nonsingular, $r = k$ and the ordinary inverse may be used.

## Depends on

- [Linear Simultaneous Equations Model](linear-simultaneous-equations-model.md)

## Proof depends on

- [GMM Asymptotic Normality](../gmm-and-moment-conditions/gmm-asymptotic-normality.md)

## Proof route

Let $S$ be the asymptotic covariance between $\sqrt{n}(\hat\beta_0 - \beta)$ and $\sqrt{n}\,\hat q$, so $S = C - V_0$, and let $V_q = V_1 - C - C^\top + V_0$ be the asymptotic variance of $\sqrt{n}\,\hat q$. For a fixed matrix $M$, the estimator $\hat\beta_0 + M\hat q$ is consistent under $H_0$ and has asymptotic variance

$$
V_0 + M S^\top + S M^\top + M V_q M^\top .
$$

Take $M = -tS$ with $t \gt 0$. The asymptotic variance becomes $V_0 - 2t\,SS^\top + t^2 S V_q S^\top$, and its trace minus $\operatorname{tr} V_0$ equals $-2t\operatorname{tr}(SS^\top) + t^2 \operatorname{tr}(S V_q S^\top)$. If $S \ne 0$ then $\operatorname{tr}(SS^\top) \gt 0$, so this is negative for small $t$, and the difference from $V_0$ cannot be positive semidefinite, contradicting efficiency. Hence $S = 0$, so $C = V_0$ and $V_q = V_1 - V_0$; the limit of $\sqrt{n}\,\hat q$ follows from the continuous mapping theorem applied to the joint limit.

For the statistic, let $Z \sim \mathcal{N}(0, \Sigma)$ with $\Sigma = V_1 - V_0$ of rank $r$, and write $\Sigma = U D U^\top$ with $U$ a $k \times r$ matrix with orthonormal columns and $D$ diagonal positive. Then $\Sigma^{+} = U D^{-1} U^\top$, the vector $D^{-1/2}U^\top Z$ is standard normal in $\mathbb{R}^r$, and $Z$ lies in the column space of $U$ almost surely, so $Z^\top \Sigma^{+} Z = \lVert D^{-1/2}U^\top Z\rVert^2 \sim \chi^2_r$. The Moore–Penrose inverse is continuous on the set of matrices of a fixed rank, so the rank condition gives $(\hat V_1 - \hat V_0)^{+} \to \Sigma^{+}$ in probability, and Slutsky's lemma yields $H \xrightarrow{d} \chi^2_r$.

## Sources

- J. A. Hausman, "Specification Tests in Econometrics", *Econometrica* 46(6):1251–1271, 1978, [doi:10.2307/1913827](https://doi.org/10.2307/1913827).
