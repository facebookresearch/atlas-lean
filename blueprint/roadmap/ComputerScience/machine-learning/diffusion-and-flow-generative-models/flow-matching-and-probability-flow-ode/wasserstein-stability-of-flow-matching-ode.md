# Wasserstein-2 stability of flow matching via Grönwall's inequality

If a learned flow-matching field $v_t$ matches the true velocity $u_t$ within $L^2$ error $\varepsilon$ and $v_t$ is $L_t$-Lipschitz in space, then from a shared initial law $p_0$, $W_2(\hat{p}_1, p_1) \le e^{\int_0^1 L_s\, ds} \varepsilon$.

Let $d \ge 1$, let $u_t, v_t : \mathbb{R}^d \to \mathbb{R}^d$ ($t \in [0, 1]$) be continuous time-dependent vector fields generating flows $(X_t)$ and $(\hat{X}_t)$ started from the same initial random vector $X_0 = \hat{X}_0 \sim p_0 \in \mathcal{P}_2(\mathbb{R}^d)$, with marginal laws $p_t = \operatorname{Law}(X_t)$ and $\hat{p}_t = \operatorname{Law}(\hat{X}_t)$.

Assume that:

1. the learned field $v_t$ is spatially $L_t$-Lipschitz for an integrable function $L : [0, 1] \to [0, \infty)$: $\|v_t(x) - v_t(y)\|_2 \le L_t \|x - y\|_2$ for all $x, y \in \mathbb{R}^d$;
2. the integrated $L^2$ velocity-matching error satisfies

    $$
    \left( \int_{0}^{1} \mathbb{E}_{X_t \sim p_t}\Bigl[\bigl\|v_t(X_t) - u_t(X_t)\bigr\|_2^2\Bigr] dt \right)^{1/2} \le \varepsilon.
    $$

Then the terminal Wasserstein-2 distance satisfies (Benton, Deligiannidis, and Doucet, Theorem 1):

$$
W_2(\hat{p}_1, p_1) \le \exp\!\left(\int_{0}^{1} L_s \, ds\right) \varepsilon.
$$

The proof differentiates $g(t) = \mathbb{E}[\|\hat{X}_t - X_t\|_2^2]$ under the synchronous coupling $X_0 = \hat{X}_0$, applies Cauchy–Schwarz and $L_t$-Lipschitzness of $v_t$ to obtain $g'(t) \le 2 L_t g(t) + 2 \sqrt{g(t)} \delta(t)$ (where $\delta(t)^2 = \mathbb{E}[\|v_t(X_t) - u_t(X_t)\|_2^2]$), integrates by Grönwall's inequality, and bounds $\int_0^1 \delta(s)\, ds \le \varepsilon$ by Cauchy–Schwarz.

## Depends on

- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Probability paths, flow maps, and the continuity equation](probability-path-and-continuity-equation.md)

## Proof depends on

- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Triangle inequality for the Wasserstein distance](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-triangle.md)
- [Probability paths, flow maps, and the continuity equation](probability-path-and-continuity-equation.md)

## Sources

- J. Benton, G. Deligiannidis, and A. Doucet, *Error bounds for flow matching methods*, Transactions on Machine Learning Research (2024), Theorem 1. <https://openreview.net/forum?id=uqQPyWFDhY>
- M. S. Albergo and E. Vanden-Eijnden, *Building normalizing flows with stochastic interpolants*, Eleventh International Conference on Learning Representations (ICLR 2023), Proposition 3. <https://openreview.net/forum?id=li7qeBbCR1t>
