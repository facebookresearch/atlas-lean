# Statistical efficiency of score matching is governed by isoperimetry

For exponential families, the asymptotic variance of score matching exceeds that of maximum likelihood by at most a factor governed by the Poincaré constant and the smoothness of the sufficient statistics, and sparse cuts make score matching inefficient.

**Theorem (statistical efficiency of score matching).** Let $p_\theta(x) \propto \exp\bigl( \langle \theta, F(x) \rangle \bigr)$ be an exponential family on $\mathbb{R}^d$ with sufficient statistics $F : \mathbb{R}^d \to \mathbb{R}^m$, and let $(JF)_X$ be the Jacobian of $F$ at $X \sim p_\theta$. Assume the smoothness and decay conditions under which score matching is consistent, that $\mathbb{E}[(JF)_X (JF)_X^\top]$ and the Fisher information $\operatorname{Cov}(F(X))$ are invertible, and that the moments below are finite. Then $\sqrt n (\hat\theta_{\mathrm{MLE}} - \theta) \to N(0, \Gamma_{\mathrm{MLE}})$ with $\Gamma_{\mathrm{MLE}} = \operatorname{Cov}(F(X))^{-1}$, and $\sqrt n (\hat\theta_{\mathrm{SM}} - \theta) \to N(0, \Gamma_{\mathrm{SM}})$ with

$$
\Gamma_{\mathrm{SM}} = \mathbb{E}\bigl[ (JF)_X (JF)_X^\top \bigr]^{-1} \, \Sigma_{(JF)_X (JF)_X^\top \theta + \Delta F} \, \mathbb{E}\bigl[ (JF)_X (JF)_X^\top \bigr]^{-1} ,
$$

where $\Sigma_Y$ is the covariance of $Y$.

1. If $p_\theta$ satisfies a Poincaré inequality with constant $C_P$, or only its restricted form $\operatorname{Var}(\langle w, F(X) \rangle) \le C_P \, \mathbb{E}\|\nabla_x \langle w, F(X) \rangle\|_2^2$ for all $w$, then

$$
\| \Gamma_{\mathrm{SM}} \|_{\mathrm{OP}} \le 2 C_P^2 \, \|\Gamma_{\mathrm{MLE}}\|_{\mathrm{OP}}^2 \Bigl( \|\theta\|^2 \, \mathbb{E}\|(JF)_X\|_{\mathrm{OP}}^4 + \mathbb{E}\|\Delta F\|_2^2 \Bigr) .
$$

2. Conversely, let $p_{\theta_1^*}$ belong to an exponential family with statistic $F_1$, and let $S$ be a set with smooth compact boundary of positive reach such that $\mathbf{1}_S$ is not an affine function of $F_1$. Enlarge the family by the smoothed statistic $F_2 = \mathbf{1}_S * \psi_\gamma$ for a mollifier $\psi_\gamma$ at a small enough scale $\gamma > 0$ (in the range given in the source). Then at the truth $(\theta_1^*, 0)$ there is a direction $w$ with

$$
\frac{\langle w, \Gamma_{\mathrm{SM}} w \rangle}{\langle w, \Gamma_{\mathrm{MLE}} w \rangle} \ge c' \, \frac{\min\{ \Pr(X \in S), \Pr(X \notin S) \}}{\gamma \int_{\partial S} p(x) \, dx}
$$

up to the further constant factor of the source, so score matching is much less efficient than maximum likelihood when $S$ is a sparse cut, that is, when the density on $\partial S$ is small compared with the masses on either side.

## Expansion

Score matching is an M-estimator whose asymptotic covariance has the sandwich form above. The Poincaré inequality bounds $\operatorname{Cov}(F(X))$ by $C_P$ times $\mathbb{E}[(JF)_X (JF)_X^\top]$, which converts the outer inverses into $\Gamma_{\mathrm{MLE}}$ at the cost $C_P \|\Gamma_{\mathrm{MLE}}\|_{\mathrm{OP}}$ each; the middle covariance is bounded by twice the sum of the contributions of $(JF)_X (JF)_X^\top \theta$ and $\Delta F$, and the whole bound carries the prefactor $2 C_P^2 \|\Gamma_{\mathrm{MLE}}\|_{\mathrm{OP}}^2$. The converse shows that the gradient of the smoothed indicator is concentrated near $\partial S$, so the score-matching information in that direction is small while the likelihood information is not. Pages needed: asymptotic normality of M-estimators, the score-matching sandwich covariance, the Poincaré inequality and its restricted form, and the sparse-cut construction.

## Depends on

- [Hyvärinen's integration-by-parts score matching equivalence](../score-matching-and-tweedie/hyvarinen-score-matching-equivalence.md)

## Proof depends on

- [Hyvärinen's integration-by-parts score matching equivalence](../score-matching-and-tweedie/hyvarinen-score-matching-equivalence.md)

## Sources

- F. Koehler, A. Heckett and A. Risteski, *Statistical efficiency of score matching: the view from isoperimetry*, International Conference on Learning Representations (ICLR 2023), 2023; numbering of arXiv:2210.00726v2, Proposition 3 and Theorems 2 and 3. <https://arxiv.org/abs/2210.00726v2>
