# Wasserstein-2 stability of flow matching via Grönwall's inequality

If a learned flow-matching field $v_t$ matches the true velocity $u_t$ within $L^2$ error $\varepsilon$ and $v_t$ is $L_t$-Lipschitz in space, then from a shared initial law $p_0$, $W_2(\hat{p}_1, p_1) \le e^{\int_0^1 L_s\, ds} \varepsilon$.

Let $d \ge 1$, let $u_t, v_t : \mathbb{R}^d \to \mathbb{R}^d$ ($t \in [0, 1]$) be continuous time-dependent vector fields generating flows $(X_t)$ and $(\hat{X}_t)$ started from the same initial random vector $X_0 = \hat{X}_0 \sim p_0 \in \mathcal{P}_2(\mathbb{R}^d)$, with marginal laws $p_t = \operatorname{Law}(X_t)$ and $\hat{p}_t = \operatorname{Law}(\hat{X}_t)$.

Assume, as Benton, Deligiannidis, and Doucet do:

1. (**Assumption 1, $L^2$ approximation error.**) The integrated velocity-matching error satisfies

    $$
    \int_{0}^{1} \mathbb{E}_{X_t \sim p_t}\Bigl[\bigl\|v_t(X_t) - u_t(X_t)\bigr\|_2^2\Bigr] dt \le \varepsilon^2.
    $$

2. (**Assumption 2, unique smooth flows.**) For every starting point $x \in \mathbb{R}^d$ and every starting time $s \in [0, 1]$ there is exactly one flow $(Y^x_{s,t})_{t \in [s,1]}$ with velocity field $v_t$ and $Y^x_{s,s} = x$, and exactly one flow $(Z^x_{s,t})_{t \in [s,1]}$ with velocity field $u_t$ and $Z^x_{s,s} = x$. Both flows are continuously differentiable functions of $(x, s, t)$.
3. (**Assumption 3, regularity of the learned field.**) $v_t(x)$ is differentiable in $t$ and in $x$, and at every time $t \in (0, 1)$ the map $x \mapsto v_t(x)$ is Lipschitz with a constant $L_t$.

Assume in addition that $t \mapsto L_t$ is Lebesgue integrable on $(0, 1)$.

Then the terminal Wasserstein-2 distance satisfies (Benton, Deligiannidis, and Doucet, Theorem 1, under Assumptions 1–3):

$$
W_2(\hat{p}_1, p_1) \le \exp\!\left(\int_{0}^{1} L_s \, ds\right) \varepsilon.
$$

The proof of Benton, Deligiannidis, and Doucet (arXiv:2305.16860v2 (2024), Section 3.1, p. 5) bounds the distance of the two flows for each starting point $x$ before it averages over $x$. Write $Z_s = Z^x_{0,s}$, and let $\nabla_x Y^x_{s,t}$ be the Jacobian matrix of $x \mapsto Y^x_{s,t}$. The Alekseev–Gröbner formula (their Proposition 2) gives $Y^x_{0,t} - Z^x_{0,t} = \int_0^t \nabla_x Y^{Z_s}_{s,t} \bigl(v_s(Z_s) - u_s(Z_s)\bigr)\, ds$. From $Y^x_{s,t} = x + \int_s^t v_r(Y^x_{s,r})\, dr$ and the Lipschitz bound of item 3, Grönwall's lemma with the coefficient $L_t$ bounds the operator norm of $\nabla_x Y^x_{s,t}$, taken for the Euclidean norm, by $\exp\bigl(\int_s^t L_r\, dr\bigr) \le K$, where $K = \exp\bigl(\int_0^1 L_r\, dr\bigr)$. At $t = 1$ this gives $\|Y^x_{0,1} - Z^x_{0,1}\|_2 \le K \int_0^1 \|v_s(Z_s) - u_s(Z_s)\|_2\, ds$. For $x = X_0 \sim p_0$ the left side is $\|\hat{X}_1 - X_1\|_2$ and $Z_s = X_s$; squaring and taking expectations, they get $\mathbb{E}[\|\hat{X}_1 - X_1\|_2^2] \le K^2 \int_0^1 \mathbb{E}[\|v_s(X_s) - u_s(X_s)\|_2^2]\, ds \le K^2 \varepsilon^2$, and they conclude with $W_2(\hat{p}_1, p_1) \le \mathbb{E}[\|\hat{X}_1 - X_1\|_2^2]^{1/2}$.

## Depends on

- [Generalized Gronwall inequality](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/generalized-gronwall-inequality.md)
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Probability paths, flow maps, and the continuity equation](probability-path-and-continuity-equation.md)

## Proof depends on

- [Generalized Gronwall inequality](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/generalized-gronwall-inequality.md)
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Triangle inequality for the Wasserstein distance](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-triangle.md)
- [Probability paths, flow maps, and the continuity equation](probability-path-and-continuity-equation.md)

## Sources

- J. Benton, G. Deligiannidis, and A. Doucet, *Error bounds for flow matching methods*, Transactions on Machine Learning Research (2024), Theorem 1. <https://openreview.net/forum?id=uqQPyWFDhY>
- M. S. Albergo and E. Vanden-Eijnden, *Building normalizing flows with stochastic interpolants*, Eleventh International Conference on Learning Representations (ICLR 2023), Proposition 3. <https://openreview.net/forum?id=li7qeBbCR1t>
