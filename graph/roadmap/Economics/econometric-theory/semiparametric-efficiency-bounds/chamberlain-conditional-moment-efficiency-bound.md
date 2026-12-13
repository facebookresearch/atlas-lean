# Chamberlain semiparametric efficiency bound for conditional moment restrictions

For a model defined solely by conditional moment restrictions $\mathbb{E}[\rho(Y, X, \theta_0) \mid X] = 0$, the sharp semiparametric efficiency bound is $(\mathbb{E}[D(X)^\top \Sigma(X)^{-1} D(X)])^{-1}$, achieved by GMM with the optimal instrument matrix $D(X)^\top \Sigma(X)^{-1}$.

Let $(Y, X)$ satisfy the conditional moment restriction $\mathbb{E}[\rho(Y, X, \theta_0) \mid X] = 0$ for an unknown parameter $\theta_0 \in \operatorname{int}(\Theta) \subseteq \mathbb{R}^k$ and known residual map $\rho$ taking values in $\mathbb{R}^r$, continuously differentiable in $\theta$ near $\theta_0$, with no further restriction on the joint distribution $P$ of $(Y, X)$. Define the conditional Jacobian and conditional residual covariance:

$$
D(X) = \mathbb{E}\bigl[\nabla_\theta \rho(Y, X, \theta_0) \mid X\bigr] \in \mathbb{R}^{r \times k}, \qquad \Sigma(X) = \operatorname{Var}\bigl(\rho(Y, X, \theta_0) \mid X\bigr) \in \mathbb{R}^{r \times r}.
$$

Assume $\Sigma(X)$ is almost surely positive definite and the $k \times k$ information matrix $I_0 = \mathbb{E}[D(X)^\top \Sigma(X)^{-1} D(X)]$ is finite and invertible.

**Theorem (Chamberlain 1987, Theorem 2).**

1. The semiparametric efficient influence function for $\theta_0$ is

    $$
    \tilde{\psi}(Y, X) = -I_0^{-1} D(X)^\top \Sigma(X)^{-1} \rho(Y, X, \theta_0),
    $$

    and the [semiparametric efficiency bound](semiparametric-efficiency-bound-theorem.md) is

    $$
    V_{\mathrm{Ch}}^* = \Bigl(\mathbb{E}\bigl[D(X)^\top \Sigma(X)^{-1} D(X)\bigr]\Bigr)^{-1}.
    $$

2. For any measurable instrument matrix $A(X) \in \mathbb{R}^{k \times r}$ with $\mathbb{E}[A(X) D(X)]$ nonsingular and $\mathbb{E}[A(X)\Sigma(X)A(X)^\top]$ finite, the GMM asymptotic covariance for $g(Y, X, \theta) = A(X)\rho(Y, X, \theta)$,

    $$
    V_{\mathrm{GMM}}(A) = \bigl(\mathbb{E}[A(X)D(X)]\bigr)^{-1} \mathbb{E}\bigl[A(X)\Sigma(X)A(X)^\top\bigr] \bigl(\mathbb{E}[A(X)D(X)]\bigr)^{-\top},
    $$

    satisfies $V_{\mathrm{GMM}}(A) \succeq V_{\mathrm{Ch}}^*$, with equality at $A^*(X) = D(X)^\top \Sigma(X)^{-1}$.

**Proof sketch.** Differentiating $\mathbb{E}[\rho(Y, X, \theta_\eta) \mid X] = 0$ along any regular parametric submodel with score $s(Y, X)$ yields $\mathbb{E}[s \rho \mid X] = -D(X) \dot{\theta}_0$. Projecting onto the tangent space of scores satisfying this constraint yields the efficient score $S_{\mathrm{eff}} = -D(X)^\top \Sigma(X)^{-1} \rho(Y, X, \theta_0)$ with information $\mathbb{E}[S_{\mathrm{eff}} S_{\mathrm{eff}}^\top] = I_0$; matrix Cauchy–Schwarz in the Loewner order shows $V_{\mathrm{GMM}}(A) \succeq I_0^{-1}$ with equality at $A^*(X)$.

## Depends on

- [Semiparametric convolution and efficiency bound theorem](semiparametric-efficiency-bound-theorem.md)
- [Hansen optimal GMM weighting matrix and asymptotic efficiency bound](../gmm-and-moment-conditions/hansen-optimal-weighting-and-efficiency-bound.md)

## Proof depends on

- [Efficient influence function as the orthogonal projection onto the tangent space](efficient-influence-function-projection.md)
- [Hansen optimal GMM weighting matrix and asymptotic efficiency bound](../gmm-and-moment-conditions/hansen-optimal-weighting-and-efficiency-bound.md)

## Sources

- Gary Chamberlain, "Asymptotic efficiency in estimation with conditional moment restrictions", *Journal of Econometrics* 34(3):305–334, 1987, [doi:10.1016/0304-4076(87)90015-7](https://doi.org/10.1016/0304-4076(87)90015-7), Section 2, Theorem 2 (pp. 311–317).
- Whitney K. Newey, "Semiparametric efficiency bounds", *Journal of Applied Econometrics* 5(2):99–135, 1990, [doi:10.1002/jae.3950050202](https://doi.org/10.1002/jae.3950050202), Section 4 (pp. 113–116).
